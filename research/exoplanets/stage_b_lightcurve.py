# Stage B: TESS candidates refuted from their own light curves, through the ZFL numeric floor.
# BLIND like stage A: reads TIC, TOI, period, epoch, duration, depth and stellar radius / mass / teff only.
# Light curves: MAST via lightkurve (SPOC 2-min PDCSAP first, then TESS-SPOC / QLP FFI), cached on HDD.
#
# Measurement (plain, declared before the run):
#  each transit window = the epoch +- 0.5 T14 is "in"; 1.0..2.5 T14 on both sides is the local baseline (a straight line
#  fitted to it); in-transit points are the central half (|dt| < 0.25 T14). Depth of one group of transits = mean of
#  the per-transit depths (each = mean of 1 - f/baseline over its in-points); its error = the larger of the per-transit
#  scatter / sqrt(N) and the point scatter / sqrt(n) (2026-12-08: the point error alone refuted 79 known planets).
#  A group with < 3 transits or < 20 in-points is not used.
# Laws:
#  B1 odd/even: a planet at the TOI period gives the same depth on odd and even transits. Odd and even depths as K-sigma
#               intervals; if 'odd <= even' or 'odd >= even' is REFUTED, the candidate is refuted (an eclipsing binary
#               at twice the period). K = 3 (declared; stage A used 2 for catalogue numbers).
#  B2 secondary: at phase 0.5 a planet can hide at most reflected + thermal light:
#               delta_sec <= (Rp/a)^2 * Ag + (Rp/Rs)^2 * B(Tday, 1000nm) / B(Teff, 1000nm),
#               Ag <= 1, Rp <= RMAX, Tday <= Teff * sqrt(Rs/a) * (2/3)^(1/4) (zero albedo, no redistribution); the Planck
#               ratio is largest at the red edge of the TESS band (Tday < Teff), so 1000 nm bounds the whole band.
#               An eccentric orbit moves the eclipse away from 0.5 -> nothing is seen there -> no refutation, never a false one.
import csv, json, math, os, re, sys, pathlib, warnings
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))  # the ZTL root
import zfl
warnings.filterwarnings("ignore")

BASE = os.environ.get("EXOPLANETS_BASE", os.path.expanduser("~/exoplanets"))  # the data folder, outside the repository
SRC, CACHE = f"{BASE}/data/toi_2026-12-08.csv", f"{BASE}/data/lc"
RMAX, R_E_PER_R_SUN, R_SUN_PER_AU, K = 28.0, 109.08, 215.03, 3.0
PHYS = ["TIC ID", "TOI", "Epoch (BJD)", "Period (days)", "Duration (hours)", "Depth (ppm)",
        "Stellar Radius (R_Sun)", "Stellar Radius (R_Sun) err", "Stellar Mass (M_Sun)", "Stellar Mass (M_Sun) err",
        "Stellar Eff Temp (K)", "Stellar Eff Temp (K) err"]

def num(s):
    try:
        x = float(s); return x if x == x else None
    except (TypeError, ValueError):
        return None

def fx(x):
    t = f"{x:.15f}".rstrip("0"); return t + "0" if t.endswith(".") else t

def iv(a, b): return f"[{fx(a)},{fx(b)}]"

def row(n, val, g, m):
    return {"name": n, "status": "verified", "ground": re.sub(r"[^A-Za-z0-9]+", "-", g).strip("-"), "value": val, "means": m}

def judge(rows, claim):
    r = zfl.run({"rows": rows, "claim": claim})
    if not r.get("ok"):
        raise SystemExit(f"ZFL refused the document: {r.get('issues')}\nclaim: {claim}")
    return r["report"]["numeric"]["disposition"]

def load_lc(tic):
    """Returns (time BTJD+2457000 -> BJD, normalized flux) or None. Cached as npz."""
    f = f"{CACHE}/{tic}.npz"
    if os.path.exists(f):
        z = np.load(f); return (z["t"], z["f"], str(z["src"])) if z["t"].size else None
    import lightkurve as lk
    t_all, f_all, src = [], [], "none"
    for author in ("SPOC", "TESS-SPOC", "QLP"):
        try:
            res = lk.search_lightcurve(f"TIC {tic}", mission="TESS", author=author)
            if author == "SPOC" and len(res):
                # 20-s 'fast' products duplicate the 2-min ones; mixing both counted every point twice and shrank the
                # depth error by sqrt(2) (found 2026-12-08 on the first 250 targets). Only 120 s for SPOC.
                res = res[np.isclose(np.asarray(res.exptime.value, float), 120.0)]
            if len(res) == 0: continue
            keep, seen = [], set()  # one product per sector, whatever the author
            for i, msn in enumerate(np.atleast_1d(res.mission)):
                if msn not in seen: seen.add(msn); keep.append(i)
            res = res[keep]
            col = res.download_all(download_dir=f"{BASE}/data/mast", quality_bitmask="default")
            for lc in col:
                lc = lc.remove_nans().normalize()
                t_all.append(np.asarray(lc.time.value, float) + 2457000.0); f_all.append(np.asarray(lc.flux.value, float))
            src = author; break
        except TimeoutError:  # the caller's time limit (prefetch.py): do NOT cache an empty answer for a server that hung
            raise
        except Exception as e:  # recorded, not hidden
            src = f"error:{type(e).__name__}"
    t = np.concatenate(t_all) if t_all else np.array([]); fl = np.concatenate(f_all) if f_all else np.array([])
    os.makedirs(CACHE, exist_ok=True); np.savez(f, t=t, f=fl, src=src)
    return (t, fl, src) if t.size else None

def group_depth(t, f, centers, T):
    """Depth over a set of transit centers; returns (depth, err, n_points, n_transits) or None.
    The error is the LARGER of two: the scatter of the per-transit depths / sqrt(N) (it carries red noise and the
    sector-to-sector systematics) and the scatter of all in-points / sqrt(n) (white noise). With the point error alone
    (the first version) 79 of 1391 known planets were refuted by odd/even on 2026-12-08: on 135.01 the point error gave
    a 5-sigma odd/even split that the transit-to-transit scatter puts at ~1 sigma. Fewer than 3 transits -> None (OPEN)."""
    per, pts = [], []
    for c in centers:
        dt = t - c
        w = np.abs(dt) < 2.5 * T
        if w.sum() < 10: continue
        bl = w & (np.abs(dt) > 1.0 * T)
        cin = np.abs(dt) < 0.25 * T
        if bl.sum() < 10 or cin.sum() < 3: continue
        p = np.polyfit(dt[bl], f[bl], 1)
        v = 1.0 - f[cin] / np.polyval(p, dt[cin])
        per.append(float(v.mean())); pts.append(v)
    if len(per) < 3: return None
    v = np.concatenate(pts)
    if v.size < 20: return None
    per = np.asarray(per)
    err = max(float(per.std(ddof=1) / math.sqrt(per.size)), float(v.std(ddof=1) / math.sqrt(v.size)))
    return float(per.mean()), err, int(v.size), int(per.size)

# Tried 2026-12-09 and dropped: odd/even compared only inside one contiguous stretch, each transit divided by its
# stretch mean (to cancel sector-to-sector dilution for WASP-180 A b). MEASURED on the 2713 labelled TOIs: planets
# falsely refuted 1 -> 3 (TOI 200.01 = DS Tuc A b, young spotted star; TOI 1469.02), FP refuted 42 -> 43, and
# WASP-180 A b still refuted. A stretch holding one odd and one even transit makes the two relative depths sum to 2,
# i.e. dependent, while they entered the judge as independent intervals. Verdicts kept:
# stage_b_verdicts.labelled_segments.jsonl.

def group_depth_one(t, f, c, T):
    """One transit: (depth, in-point values) or None."""
    dt = t - c
    w = np.abs(dt) < 2.5 * T
    if w.sum() < 10: return None
    bl = w & (np.abs(dt) > 1.0 * T)
    cin = np.abs(dt) < 0.25 * T
    if bl.sum() < 10 or cin.sum() < 3: return None
    p = np.polyfit(dt[bl], f[bl], 1)
    v = 1.0 - f[cin] / np.polyval(p, dt[cin])
    return float(v.mean()), v

def judge_one(t):
    out = {"toi": t["TOI"], "tic": t["TIC ID"], "rules": {}, "meas": {}}
    P, E, T = num(t["Period (days)"]), num(t["Epoch (BJD)"]), num(t["Duration (hours)"])
    if not (P and E and T and P > 0 and T > 0): out["skip"] = "no ephemeris"; return out
    T /= 24.0
    lc = load_lc(t["TIC ID"])
    if lc is None: out["skip"] = "no light curve"; return out
    tt, ff, src = lc; out["src"] = src
    n0, n1 = math.floor((tt.min() - E) / P) - 1, math.ceil((tt.max() - E) / P) + 1
    ns = np.arange(n0, n1 + 1)
    odd = group_depth(tt, ff, E + P * ns[ns % 2 == 1], T)
    even = group_depth(tt, ff, E + P * ns[ns % 2 == 0], T)
    out["meas"]["odd"], out["meas"]["even"] = odd, even
    if odd and even:
        rows = [row("o", iv(odd[0] - K * odd[1], odd[0] + K * odd[1]), "odd transits 3 sigma", "depth of odd transits"),
                row("e", iv(even[0] - K * even[1], even[0] + K * even[1]), "even transits 3 sigma", "depth of even transits")]
        a, b = judge(rows, "o <= e"), judge(rows, "o >= e")
        out["rules"]["B1_odd_even"] = "REFUTED" if "REFUTED" in (a, b) else ("EARNED" if a == b == "EARNED" else "OPEN")
    sec = group_depth(tt, ff, E + P * (ns + 0.5), T)
    out["meas"]["sec"] = sec
    rs, rse = num(t["Stellar Radius (R_Sun)"]), num(t["Stellar Radius (R_Sun) err"])
    m, me = num(t["Stellar Mass (M_Sun)"]), num(t["Stellar Mass (M_Sun) err"])
    te, tee = num(t["Stellar Eff Temp (K)"]), num(t["Stellar Eff Temp (K) err"])
    if sec and None not in (rs, rse, m, me, te, tee) and rs - K * rse > 0 and m - K * me > 0:
        # every formula of the law is in the ZFL claim; Python only turns the catalogue numbers into rows
        rows = [row("s", iv(sec[0] - K * sec[1], sec[0] + K * sec[1]), "phase 0.5 window 3 sigma", "depth at phase 0.5"),
                row("rs", iv(rs - K * rse, rs + K * rse), "TIC radius 3 sigma", "stellar radius, R_sun"),
                row("m", iv(m - K * me, m + K * me), "TIC mass 3 sigma", "stellar mass, M_sun"),
                row("te", iv(te - K * tee, te + K * tee), "TIC teff 3 sigma", "stellar effective temperature, K"),
                row("p", fx(P), "TOI period", "orbital period, days")]
        A = f"({R_SUN_PER_AU}*exp(ln(m*(p/365.25)*(p/365.25))/3))"          # semi-major axis, R_sun (Kepler III)
        RP = f"({RMAX}/{R_E_PER_R_SUN})"                                     # largest planet radius, R_sun
        TD = f"(te*sqrt(rs/{A})*0.9036020037)"                               # hottest dayside, K; (2/3)^(1/4) rounded UP (looser bound)
        C = "14387.7686"                                                     # h c / (k * 1000 nm) = 14387.76878 K rounded DOWN (looser bound)
        out["rules"]["B2_secondary"] = judge(rows, f"s <= ({RP}/{A})*({RP}/{A}) + ({RP}/rs)*({RP}/rs)"
                                                   f"*(exp({C}/te) - 1)/(exp({C}/{TD}) - 1)")
    return out

def main():
    which = sys.argv[1]  # a file with one TOI per line (chosen by the caller; the judge never sees why)
    want = set(open(which).read().split())
    out_path = f"{BASE}/stage_b_verdicts.jsonl"
    done = {json.loads(l)["toi"] for l in open(out_path)} if os.path.exists(out_path) else set()
    rows = [{k: r.get(k, "") for k in PHYS} for r in csv.DictReader(open(SRC)) if r["TOI"] in want and r["TOI"] not in done]
    from judge_stamp import stamp; stamp(out_path)
    with open(out_path, "a") as fo:
        for i, t in enumerate(rows):
            fo.write(json.dumps(judge_one(t)) + "\n"); fo.flush()
            print(f"{i + 1}/{len(rows)} {t['TOI']}", flush=True)

if __name__ == "__main__":
    main()
