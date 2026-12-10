# Stage A: TESS planet candidates refuted from the TOI table alone, through the ZFL numeric floor.
# BLIND: this script reads only physical columns (period, duration, depth, stellar radius / mass / logg).
# It never reads 'TESS Disposition', 'TFOPWG Disposition' or 'Comments'; scoring is a separate script.
# Source: ExoFOP TOI table, downloaded 2026-12-08 (sha256 f3e0b7f7...e5ba), copy on HDD.
#
# Laws (declared BEFORE the run, from physics, not tuned on the labels):
#  L1 size:     a planet's radius is at most RMAX = 28 R_earth (2.5 R_Jup; the largest inflated hot Jupiters ~2.1 R_Jup).
#               Limb darkening deepens a central transit by at most LD = 1.4 times k^2, grazing only makes k larger,
#               so Rp >= Rs * sqrt(depth / LD).  Refuted if even that minimum exceeds RMAX.
#  L2 duration: a transit across this star lasts at most T14 <= (P/pi) * asin((Rs+Rp)/a) * sqrt((1+e)/(1-e)),
#               a from Kepler's third law with the star's mass; asin(x) <= pi*x/2 on [0,1] gives the bound used:
#               T14 <= P * (Rs+Rp) / (2a) * sqrt((1+e)/(1-e)), with Rp <= RMAX.  Reported at e_max = 0, 0.5, 0.9.
# ALL arithmetic of the laws is in the ZFL claim (numeric floor, interval-sound); Python only parses the table into rows.
#               (If a < Rs+Rp the bound is > P/2 anyway and no real T14 exceeds it, so no special case is needed.)
# Every measured number enters as a 2-sigma interval ("verified" rows); a missing error -> the rule is not applied (OPEN).
import csv, json, os, re, sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))  # the ZTL root
import zfl

BASE = os.environ.get("EXOPLANETS_BASE", os.path.expanduser("~/exoplanets"))  # the data folder, outside the repository
SRC = f"{BASE}/data/toi_2026-12-08.csv"
OUT = f"{BASE}/stage_a_verdicts.jsonl"
RMAX, LD, K = 28.0, 1.4, 2.0
R_E_PER_R_SUN, R_SUN_PER_AU = 109.08, 215.03
PHYS = ["TOI", "Period (days)", "Duration (hours)", "Duration (hours) err", "Depth (ppm)", "Depth (ppm) err",
        "Stellar Radius (R_Sun)", "Stellar Radius (R_Sun) err", "Stellar Mass (M_Sun)", "Stellar Mass (M_Sun) err",
        "Stellar log(g) (cm/s^2)", "Stellar log(g) (cm/s^2) err"]

def num(s):
    try:
        x = float(s); return x if x == x else None
    except (TypeError, ValueError):
        return None

def fx(x):  # the ledger reads no exponent notation (E_UNREADABLE on 9.75e-05, 2026-12-08)
    t = f"{x:.15f}".rstrip("0"); return t + "0" if t.endswith(".") else t

def iv(c, e, lo=None):
    if c is None or e is None: return None
    a, b = c - K * abs(e), c + K * abs(e)
    if lo is not None: a = max(a, lo)
    return f"[{fx(a)},{fx(b)}]"

def row(n, val, g, m): return {"name": n, "status": "verified", "ground": re.sub(r"[^A-Za-z0-9]+", "-", g).strip("-"), "value": val, "means": m}

def judge(rows, claim):
    r = zfl.run({"rows": rows, "claim": claim})
    if not r.get("ok"):  # the instrument must not fail silently (a NOT_OK once scored as 'not refuted', 2026-12-08)
        raise SystemExit(f"ZFL refused the document: {r.get('issues')}\nclaim: {claim}")
    return r["report"]["numeric"]["disposition"]

def stellar_mass(t):
    """Rows and the ZFL expression for the star's mass in M_sun. Every formula lives in the ZFL claim, not here."""
    m, me = num(t["Stellar Mass (M_Sun)"]), num(t["Stellar Mass (M_Sun) err"])
    if m is not None and me is not None and m > 0:
        return [row("m", iv(m, me, lo=1e-3), "TIC mass, 2 sigma", "stellar mass, M_sun")], "m"
    g, ge = num(t["Stellar log(g) (cm/s^2)"]), num(t["Stellar log(g) (cm/s^2) err"])
    if g is None or ge is None: return None, None
    # M/M_sun = g R^2 / (G M_sun / R_sun^2) = 10^logg * (R/R_sun)^2 / 27420 (the Sun's surface gravity, cm/s^2)
    return [row("lg", iv(g, ge), "TIC logg, 2 sigma", "stellar surface gravity, log10 cm/s^2")], "(exp(ln(10)*lg)*rs*rs/27420)"

def main():
    rows_in = list(csv.DictReader(open(SRC)))
    from judge_stamp import stamp; stamp(OUT)
    out = open(OUT, "w")
    for t in rows_in:
        t = {k: t.get(k, "") for k in PHYS}  # blindness: only physical columns survive this line
        v = {"toi": t["TOI"], "rules": {}}
        dep, depe = num(t["Depth (ppm)"]), num(t["Depth (ppm) err"])
        rs, rse = num(t["Stellar Radius (R_Sun)"]), num(t["Stellar Radius (R_Sun) err"])
        D, RS = iv(dep and dep * 1e-6, depe and depe * 1e-6, lo=0), iv(rs, rse, lo=1e-3)
        if D and RS:
            v["rules"]["L1_size"] = judge(
                [row("d", D, "TOI depth, 2 sigma", "transit depth, fraction"),
                 row("rs", RS, "TIC radius, 2 sigma", "stellar radius, R_sun")],
                f"rs*sqrt(d/{LD})*{R_E_PER_R_SUN} <= {RMAX}")
        P, dur, dure = num(t["Period (days)"]), num(t["Duration (hours)"]), num(t["Duration (hours) err"])
        MR, mexpr = stellar_mass(t)
        if P and P > 0 and dur is not None and dure is not None and RS and MR:
            DU = iv(dur, dure, lo=0)
            for e in (0.0, 0.5, 0.9):
                v["rules"][f"L2_duration_e{e}"] = judge(
                    [row("t", DU, "TOI duration, 2 sigma", "transit duration, hours"),
                     row("rs", RS, "TIC radius, 2 sigma", "stellar radius, R_sun"),
                     row("p", fx(P), "TOI period", "orbital period, days")] + MR,
                    f"t <= 24*p*(rs + {RMAX}/{R_E_PER_R_SUN})"
                    f"/(2*{R_SUN_PER_AU}*exp(ln({mexpr}*(p/365.25)*(p/365.25))/3))*sqrt((1+{e})/(1-{e}))")
        out.write(json.dumps(v) + "\n")
    print(f"judged {len(rows_in)} TOIs -> {OUT}")

if __name__ == "__main__":
    main()
