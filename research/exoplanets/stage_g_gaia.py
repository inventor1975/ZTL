# Stage G: TESS candidates refuted by the Gaia DR3 spectroscopic orbit of their own host, through the ZFL numeric floor.
# BLIND: reads the TOI period and stellar mass, the TIC -> Gaia DR3 id map and Gaia DR3 nss_two_body_orbit; never the
# TFOPWG disposition. Inputs (fetched 2026-12-09, sha256 in the run log):
#   data/gaia/tic_gaia.json   TIC id -> Gaia DR3 source_id (MAST TIC 8.2 query)
#   data/gaia/nss_orbits.ecsv Gaia DR3 nss_two_body_orbit rows for those source_ids (268 rows, TAP upload join)
#
# Law (declared before the run):
#  G0 same body: the Gaia orbit is the transiting companion when its period equals the TOI period or twice it (an
#     eclipsing binary with equal eclipses is found at half its period). Equality = both 'pg <= n*p' and 'pg >= n*p'
#     survive on 3-sigma intervals. Premise, stated in the verdict: two companions on one orbit period do not exist
#     (dynamically unstable); a chance period match with an unrelated star in the aperture is NOT excluded by this
#     law - it is why G0 is a premise and not a measurement.
#  G1 SB1 mass function: f = 1.0361e-7 * P[d] * K1^3[km/s] * (1-e^2)^(3/2) M_sun equals m2^3 sin^3 i / (m1+m2)^2.
#     sin i <= 1 and m2^3/(m1+m2)^2 grows with m2, so 'm2 <= L' implies f <= L^3/(m1+L)^2. Constant rounded DOWN
#     (looser bound).
#  G2 SB2: both spectra are seen, so m2 = m1 * K1/K2 exactly (no inclination).
#  Limits: L_planet = 0.0125 M_sun (13 Jupiter masses = 0.01241, rounded UP; the deuterium-burning line, IAU WG 2003),
#          L_star   = 0.08 M_sun (top of the hydrogen-burning range). Two claims, two verdicts: a companion above
#          L_planet and below L_star is a brown dwarf, which TFOPWG counts as a confirmed 'planet' - scored apart.
import csv, json, math, os, re, sys, pathlib
from astropy.table import Table
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from stage_b_lightcurve import num, fx, iv, row, judge, BASE, SRC, K

L_PLANET, L_STAR = 0.0125, 0.08
FCONST = "0.0000001036"   # 86400 s * 1e9 (km->m)^3 / (2 pi G M_sun) = 1.03614e-7, rounded DOWN

def val(x):
    s = str(x)
    return None if s in ("--", "nan", "None", "") else float(s)

def judge_one(t, orb):
    out = {"toi": t["TOI"], "type": str(orb["nss_solution_type"]), "rules": {}}
    p, pe = num(t["Period (days)"]), num(t["Period (days) err"])
    m, me = num(t["Stellar Mass (M_Sun)"]), num(t["Stellar Mass (M_Sun) err"])
    pg, pge = val(orb["period"]), val(orb["period_error"])
    if None in (p, pe, pg, pge) or p <= 0: out["skip"] = "no periods"; return out
    match = None
    for n in (1, 2):
        rows = [row("pg", iv(pg - K * pge, pg + K * pge), "Gaia DR3 nss period 3 sigma", "Gaia orbit period, days"),
                row("p", iv(p - K * pe, p + K * pe), "TOI period 3 sigma", "transit period, days")]
        a, b = judge(rows, f"pg <= {n}*p"), judge(rows, f"pg >= {n}*p")
        if "REFUTED" not in (a, b): match = n; break
    out["match"] = match
    if not match: return out
    if None in (m, me) or m - K * me <= 0: out["skip"] = "no stellar mass"; return out
    mrow = row("m", iv(m - K * me, m + K * me), "TIC mass 3 sigma", "host mass, M_sun")
    k1, k1e = val(orb["semi_amplitude_primary"]), val(orb["semi_amplitude_primary_error"])
    k2, k2e = val(orb["semi_amplitude_secondary"]), val(orb["semi_amplitude_secondary_error"])
    e, ee = val(orb["eccentricity"]), val(orb["eccentricity_error"])
    if None in (k1, k1e): out["skip"] = "no K1"; return out
    erow = (row("e", iv(max(0.0, e - K * ee), min(0.999, e + K * ee)), "Gaia DR3 eccentricity 3 sigma", "eccentricity")
            if None not in (e, ee) else row("e", "0", "Gaia DR3 circular solution", "eccentricity"))
    k1row = row("k", iv(max(0.0, k1 - K * k1e), k1 + K * k1e), "Gaia DR3 K1 3 sigma", "primary RV semi-amplitude, km/s")
    if None not in (k2, k2e) and k2 - K * k2e > 0:
        rows = [mrow, k1row, row("k2", iv(k2 - K * k2e, k2 + K * k2e), "Gaia DR3 K2 3 sigma", "secondary RV semi-amplitude, km/s")]
        for name, L in (("planet", L_PLANET), ("star", L_STAR)):
            out["rules"][f"G2_{name}"] = judge(rows, f"m*k/k2 <= {L}")
    else:
        pgrow = row("pg", iv(pg - K * pge, pg + K * pge), "Gaia DR3 nss period 3 sigma", "Gaia orbit period, days")
        rows = [mrow, k1row, erow, pgrow]
        f = f"{FCONST}*pg*k*k*k*sqrt((1 - e*e)*(1 - e*e)*(1 - e*e))"
        for name, L in (("planet", L_PLANET), ("star", L_STAR)):
            out["rules"][f"G1_{name}"] = judge(rows, f"{f} <= {L}*{L}*{L}/((m + {L})*(m + {L}))")
    return out

def main():
    gid = {k: v["GAIA"] for k, v in json.load(open(f"{BASE}/data/gaia/tic_gaia.json")).items() if v["GAIA"]}
    orbits = {}
    for o in Table.read(f"{BASE}/data/gaia/nss_orbits.ecsv"):
        if val(o["semi_amplitude_primary"]) is not None: orbits.setdefault(str(o["source_id"]), []).append(o)
    keep = ["TIC ID", "TOI", "Period (days)", "Period (days) err", "Stellar Mass (M_Sun)", "Stellar Mass (M_Sun) err"]
    from judge_stamp import stamp; stamp(f"{BASE}/stage_g_verdicts.jsonl")
    with open(f"{BASE}/stage_g_verdicts.jsonl", "w") as fo:
        for r in csv.DictReader(open(SRC)):
            t = {k: r.get(k, "") for k in keep}
            for o in orbits.get(gid.get(t["TIC ID"], ""), []):
                fo.write(json.dumps(judge_one(t, o)) + "\n")

if __name__ == "__main__":
    main()
