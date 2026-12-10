# CMS top-quark entanglement claims judged through the ZFL numeric floor.
# Data: HEPData ins2795514 (dilepton, D at threshold, Fig. 7) and ins2829523 (lepton+jets, TOP-23-007: D, Dtilde and the
# full spin-correlation matrix C by m(tt) bin), fetched 2026-12-09 to HDD topquark/raw (sha256 in SHA256SUMS).
#
# Conventions (arXiv:2409.11067 eqs. 6-9): D = -Tr(C)/3, entangled if D < -1/3 (Tr C > 1); Dtilde = (C_nn - C_rr - C_kk)/3,
# entangled if Dtilde > 1/3; the general separability boundary (eq. 5) C_nn + |C_rr + C_kk| > 1. Off-diagonal entries
# are published as C_ij^{+-} = C_ij +- C_ji, so C_ij = (p+m)/2, C_ji = (p-m)/2.
#
# The QM premise, its own row 'kap': the spin is not measured, it is inferred from decay angles through the spin
# analysing power kappa. CMS fit with kappa = 1 (LO theory; NLO gives 0.966 for the down-type quark), so a published
# coefficient is kappa * (true coefficient). Quantum mechanics bounds |kappa| <= 1; the row says kap in [0.01, 1] and is
# UNVERIFIED - every verdict is ON CREDIT of it (see KAP below).
#
# Two error readings, both declared, both in the claim:
#  linear  = d +- K*(stat + syst): no independence between stat and syst assumed (ZTL: independence only when declared)
#  quad    = d +- K*sqrt(stat^2 + syst^2): the independence the paper assumes.
# For the matrix: each C entry an interval d +- K*(stat + syst); NO correlations between entries are used (the covariance
# is published; ignoring it can only widen the result - a verdict EARNED here holds for every correlation).
# Bell (Horodecki): a CHSH violation is possible iff l1 + l2 > 1, the two largest eigenvalues of C^T C. Lower bound
# (Ky Fan): for two coordinate axes a, b the sum of the squared column (or row) norms of C; upper bound: the sum of all
# squares. MEASURED 2026-12-09: our quadrature Kmax for Dtilde m>800 |cos|<0.4 = 6.1, the paper's 6.1 sigma - the
# reading reproduces the published significance. 'Kmax' = the largest K (step 0.1) at which ZFL still EARNS the claim - the ZTL analogue of a significance.
import json, os, pathlib, sys, yaml
ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import zfl

BASE = os.environ.get("TOPQUARK_BASE", os.path.expanduser("~/topquark"))  # the data folder, outside the repository
RAW = f"{BASE}/raw"
KAP = {"name": "kap", "status": "unverified", "ground": "QM-decay-theory-analysing-power-bound",
       "value": "[0.01,1]", "means": "spin analysing power product; published = kap * true"}
KAP_LO = dict(KAP, value="1", ground="CMS-LO-theory-value", means="spin analysing power product as CMS assumed (LO)")
# The premise is NOT verified (|kappa| <= 1 and its sign are QM theory; CMS took kappa = 1 from LO theory, not measured),
# so ZFL's verdict on every claim is ON CREDIT - that IS the verdict. 'if_paid' re-runs the same document with the
# credit paid (kap marked verified) only to show which way the claim would go; it is never the verdict.
# (2026-12-09: I first entered kap as verified 'to see the direction' - the curator: a declaration cannot whitewash.)
PAID = lambda r: dict(r, status="verified")

def fx(x):
    t = f"{x:.12f}".rstrip("0"); return t + "0" if t.endswith(".") else t

def pt(n, v, g, m): return {"name": n, "status": "verified", "ground": g, "value": fx(v), "means": m}
def ivr(n, lo, hi, g, m): return {"name": n, "status": "verified", "ground": g, "value": f"[{fx(lo)},{fx(hi)}]", "means": m}

def judge(rows, claim):
    r = zfl.run({"rows": rows, "claim": claim})
    if not r.get("ok"): raise SystemExit(f"ZFL refused: {r.get('issues')}\n{claim}")
    return r["report"]["numeric"]["disposition"]

def kmax(make, claim_of_k):
    """largest K in 0.1 steps (<= 15) at which ZFL EARNS the claim; None if not even at K = 0."""
    best = None
    for i in range(0, 151):
        K = i / 10
        v = judge(make(K), claim_of_k(K))
        if v != "EARNED": break
        best = K
    return best

def errs(v, side):
    """(stat, syst) on the side that weakens the claim: 'up' for upper ends (D < ...), 'down' for lower ends."""
    out = []
    for e in v["errors"]:
        if "symerror" in e: out.append(abs(float(e["symerror"])))
        else: out.append(abs(float(e["asymerror"]["plus" if side == "up" else "minus"])))
    return out

def proxy_items():
    items = []
    for f, tag in [("ins2795514_Table_1.yaml", "dilepton m<400 (Fig.7 left)"), ("ins2795514_Table_2.yaml", "dilepton m<400 (Fig.7 right)")]:
        d = yaml.safe_load(open(f"{RAW}/{f}"))
        v = d["dependent_variables"][0]["values"][1]       # Observed
        items.append((tag, "D", v))
    for f, sym in [("ins2829523_Results_for_D_differential_in_m_tt_.yaml", "D"),
                   ("ins2829523_Results_for_Dtilde_m_tt__differential_for_cos_0_4.yaml", "Dtilde")]:
        d = yaml.safe_load(open(f"{RAW}/{f}"))
        for n, v in zip(d["independent_variables"][0]["values"], d["dependent_variables"][0]["values"]):
            if n["value"].startswith("$c$"): continue
            items.append(("l+jets " + n["value"].split(" for ")[1].replace("$", "").replace("\\", ""), sym, v))
    return items

def judge_proxy(tag, sym, v):
    side = "up" if sym == "D" else "down"
    st, sy = errs(v, side)
    d = float(v["value"])
    base = [pt("d", d, "HEPData-central", f"{sym} as published"), pt("st", st, "HEPData-stat", "stat error"),
            pt("sy", sy, "HEPData-syst", "syst error")]
    if sym == "D":
        lin = lambda K: f"3*(d + {K}*(st + sy))/kap < 0 - 1"
        quad = lambda K: f"3*(d + {K}*sqrt(st*st + sy*sy))/kap < 0 - 1"
    else:
        lin = lambda K: f"3*(d - {K}*(st + sy))/kap > 1"
        quad = lambda K: f"3*(d - {K}*sqrt(st*st + sy*sy))/kap > 1"
    out = {"item": tag, "proxy": sym, "value": d, "stat": st, "syst": sy}
    for K in (3, 5):
        out[f"K{K}_verdict"] = judge(base + [KAP], lin(K))
        out[f"K{K}_linear_if_paid"] = judge(base + [PAID(KAP)], lin(K))
        out[f"K{K}_quad_if_paid"] = judge(base + [PAID(KAP)], quad(K))
    out["Kmax_linear_if_paid"] = kmax(lambda K: base + [PAID(KAP)], lin)
    out["Kmax_quad_if_paid"] = kmax(lambda K: base + [PAID(KAP)], quad)
    return out

def matrix_bins(f):
    d = yaml.safe_load(open(f"{RAW}/{f}"))
    bins = {}
    for n, v in zip(d["independent_variables"][0]["values"], d["dependent_variables"][0]["values"]):
        name, _, where = n["value"].partition(" for ")
        key = name.replace("$", "").replace("\\", "").replace("{", "").replace("}", "").replace("^", "").replace("_", "")
        bins.setdefault(where.replace("$", "").replace("\\", ""), {})[key] = v
    return bins

COEF = {"Crr": "rr", "Cnn": "nn", "Ckk": "kk", "Cnr+": "pnr", "Cnr-": "mnr", "Crk+": "prk", "Crk-": "mrk",
        "Cnk+": "pnk", "Cnk-": "mnk"}

def matrix_rows(b, K):
    rows = []
    for key, n in COEF.items():
        v = b[key]; d = float(v["value"]); st, sy = errs(v, "up")
        rows.append(ivr(n, d - K * (st + sy), d + K * (st + sy), f"HEPData-{K}-sigma-linear", key))
    return rows

def judge_matrix(where, b):
    # C entries: rows r,n,k; columns r,n,k. C_nr = (pnr+mnr)/2 (row n, col r), C_rn = (pnr-mnr)/2, etc.
    C = {("r", "r"): "rr", ("n", "n"): "nn", ("k", "k"): "kk",
         ("n", "r"): "(pnr + mnr)/2", ("r", "n"): "(pnr - mnr)/2",
         ("r", "k"): "(prk + mrk)/2", ("k", "r"): "(prk - mrk)/2",
         ("n", "k"): "(pnk + mnk)/2", ("k", "n"): "(pnk - mnk)/2"}
    ax = "rnk"
    sq = lambda e: f"({e})*({e})"
    col = {a: " + ".join(sq(C[(i, a)]) for i in ax) for a in ax}
    row = {a: " + ".join(sq(C[(a, j)]) for j in ax) for a in ax}
    allsq = " + ".join(sq(C[(i, j)]) for i in ax for j in ax)
    claims = {
        "entangled_D": lambda K: "(rr + nn + kk)/kap > 1",
        "entangled_Dtilde": lambda K: "(nn - rr - kk)/kap > 1",
        "entangled_general": lambda K: "(nn + sqrt((rr + kk)*(rr + kk)))/kap > 1",
    }
    out = {"bin": where}
    for name, c in claims.items():
        out[f"{name}_K3_verdict"] = judge(matrix_rows(b, 3) + [KAP], c(3))
        out[f"{name}_K3_if_paid"] = judge(matrix_rows(b, 3) + [PAID(KAP)], c(3))
        out[f"{name}_Kmax_if_paid"] = kmax(lambda K: matrix_rows(b, K) + [PAID(KAP)], c)
    # Bell: Ky Fan lower bound over the 3 axis pairs, by columns and by rows (C^T C and C C^T share eigenvalues)
    pairs = [("r", "n"), ("r", "k"), ("n", "k")]
    lows = [f"(({src[a]}) + ({src[b2]}))/(kap*kap) > 1" for src in (col, row) for a, b2 in pairs]
    best = None
    for c in lows:
        k = kmax(lambda K: matrix_rows(b, K) + [PAID(KAP)], lambda K, c=c: c)
        if k is not None and (best is None or k > best): best = k
    out["bell_violation_Kmax_if_paid"] = best
    # no violation: only with kappa fixed at the LO value (with kap free in (0,1] it can never hold - smaller kappa
    # inflates every true coefficient)
    out["bell_impossible_K3_verdict"] = judge(matrix_rows(b, 3) + [KAP], f"({allsq})/(kap*kap) <= 1")
    out["bell_impossible_K3_if_paid_kapLO"] = judge(matrix_rows(b, 3) + [PAID(KAP_LO)], f"({allsq})/(kap*kap) <= 1")
    out["bell_impossible_K3_if_paid_kapfree"] = judge(matrix_rows(b, 3) + [PAID(KAP)], f"({allsq})/(kap*kap) <= 1")
    return out

def main():
    res = {"premise": "UNVERIFIED, so every verdict is ON CREDIT: spin inferred from decay angles through QM, |kappa| <= 1 (kapLO: kappa = 1, CMS LO theory value)", "proxy": [], "matrix": []}
    for tag, sym, v in proxy_items():
        res["proxy"].append(judge_proxy(tag, sym, v))
    for f, tag in [("Results_for_full_matrix_inclusive_from_m_tt_.yaml", "inclusive"),
                   ("ins2829523_Results_for_full_matrix_m_tt__differential.yaml", "m(tt)"),
                   ("ins2829523_Results_for_full_matrix_m_tt__differential_for_cos_0_4.yaml", "m(tt), |cos|<0.4")]:
        for where, b in matrix_bins(f).items():
            if "Crr" in b: res["matrix"].append(dict(judge_matrix(where, b), table=tag))
    out = f"{BASE}/verdicts.json"
    json.dump(res, open(out, "w"), indent=1)
    sys.path.insert(0, str(ROOT / "research" / "exoplanets")); from judge_stamp import stamp; stamp(out)
    for p in res["proxy"]: print(json.dumps(p))
    for m in res["matrix"]: print(json.dumps(m))

if __name__ == "__main__":
    main()
