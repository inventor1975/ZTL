# Step 2: one arrow (or self-degradation loop) at a time is DIRTY - it is not known whether it is there. For each of the 7
# fixed points and each of the 12 steps of the pathway the judge is asked whether the paper's next state still follows.
# EARNED = it follows whatever the reading of the dirty element. The prediction was frozen before this file was run
# (PREDICTION_doubted_arrows_20261224.md and its .sha256).
# The dirty name occurs ONCE in the formula of the node it enters (eq. 1 is monotone in the input sum, so
# "with the arrow" and "without it" are ordered): a second occurrence would let ZTL read it differently each time.
# Beside the judge, plain arithmetic computes both readings; the two must agree on every question.
# Run:  ~/bin/heavy -m 2G --cores 1 python3 research/genenet/yeast_doubted_arrows.py
import itertools, json, pathlib, sys, time
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import zfl

D = json.load(open(HERE / "yeast_li2004.json"))
N, Y0 = D["nodes"], set(D["yellow"])
ELEMENTS = [("green", e) for e in D["green"]] + [("red", e) for e in D["red"]] + [("yellow", n) for n in D["yellow"]]

def network(drop=None):
    W = {n: {} for n in N}; Y = set(Y0)
    for kind, lst, w in (("green", D["green"], 1), ("red", D["red"], -1)):
        for e in lst:
            if drop == (kind, e): continue
            a, b = e.split(">"); W[b][a] = w
    if drop and drop[0] == "yellow": Y.discard(drop[1])
    return W, Y

def value(n, v, W, Y):
    t = sum(w * v[a] for a, w in W[n].items())
    return 1 if t > 0 else 0 if t < 0 else (0 if n in Y else v[n])

def plain_step(s, W, Y):
    v = dict(zip(N, s)); return tuple(value(n, v, W, Y) for n in N)

def terms(n, W, Y, names):
    out = set()
    for bits in itertools.product((0, 1), repeat=len(names)):
        v = dict(zip(names, bits))
        if value(n, v, W, Y): out.add(bits)
    return out

def text(ts, names):
    return " | ".join("(" + " & ".join(a if b else "~" + a for a, b in zip(names, bits)) + ")" for bits in sorted(ts))

W1, Y1 = network()
def next_rows(drop):
    """the next value of every node, defined over the present state; the node the dirty element enters reads `doubt` once"""
    W0, Y0_ = network(drop); target = drop[1].split(">")[1] if drop[0] != "yellow" else drop[1]
    rows = []
    for n in N:
        names = sorted(set(W1[n]) | {n})
        with_, without = terms(n, W1, Y1, names), terms(n, W0, Y0_, names)
        if n != target:
            assert with_ == without; f = text(with_, names)
        elif with_ >= without:                      # the element can only switch the node on (a green arrow)
            f = " | ".join(x for x in (text(without, names), f"(doubt & ({text(with_ - without, names)}))" if with_ - without else "") if x)
        else:                                       # it can only switch the node off (a red arrow, a degradation loop)
            assert with_ <= without
            f = " | ".join(x for x in (text(with_, names), f"(~doubt & ({text(without - with_, names)}))" if without - with_ else "") if x)
        m = f"{n} is on at the next step"
        rows.append({"name": "next_" + n, "status": "defined", "ground": f, "means": m} if f else
                    {"name": "next_" + n, "status": "refuted", "ground": "never-on", "means": m})
    return rows, (W0, Y0_)

def ask(s, nxt, drop, rows_next):
    rows = [{"name": n, "status": "verified" if b else "refuted", "ground": "the-state-under-test", "means": f"{n} is on now"} for n, b in zip(N, s)]
    rows.append({"name": "doubt", "status": "unverified", "means": f"the element {drop[0]} {drop[1]} is there"})
    claim = " & ".join(("next_" + n) if b else ("~next_" + n) for n, b in zip(N, nxt))
    r = zfl.run({"rows": rows + rows_next, "claim": claim})
    if not r.get("ok"): raise SystemExit(f"ZFL refused: {r.get('issues')}")
    j = r["report"]["judge"]; return j["verdict"], j["disposition"]

FP = [tuple(map(int, s)) for _, s in D["table1_fixed_points"]]; BAS = [b for b, _ in D["table1_fixed_points"]]
P = [tuple(map(int, r)) for r in D["table2_pathway"]]
res = {"fixed_points": {}, "pathway": {}, "dispositions": {}}; disagree = 0; t0 = time.time()
for i, drop in enumerate(ELEMENTS):
    rows_next, (W0, Y0_) = next_rows(drop); key = f"{drop[0]} {drop[1]}"
    lost_fp, lost_step = [], []
    for b, s in zip(BAS, FP):
        v, d = ask(s, s, drop, rows_next); earned = (v == "T" and d == "EARNED")
        res["dispositions"][d] = res["dispositions"].get(d, 0) + 1
        both = plain_step(s, W1, Y1) == s and plain_step(s, W0, Y0_) == s
        disagree += earned != both
        if not earned: lost_fp.append(f"{b}:{''.join(map(str, s))}")
    for k in range(len(P) - 1):
        v, d = ask(P[k], P[k + 1], drop, rows_next); earned = (v == "T" and d == "EARNED")
        res["dispositions"][d] = res["dispositions"].get(d, 0) + 1
        both = plain_step(P[k], W1, Y1) == P[k + 1] and plain_step(P[k], W0, Y0_) == P[k + 1]
        disagree += earned != both
        if not earned: lost_step.append(k + 1)
    res["fixed_points"][key] = lost_fp; res["pathway"][key] = lost_step
    print(f"{i + 1}/{len(ELEMENTS)} {key:18s} fixed points lost: {lost_fp or '-'} | pathway steps lost: {lost_step or '-'}", flush=True)
nfp = sum(len(v) for v in res["fixed_points"].values()); nel = sum(1 for v in res["pathway"].values() if v)
res.update({"questions_fixed_points": len(ELEMENTS) * len(FP), "not_earned_fixed_points": nfp,
            "elements_breaking_the_pathway": nel, "judge_vs_plain_disagreements": disagree})
print(f"fixed points: {len(ELEMENTS) * len(FP) - nfp} EARNED of {len(ELEMENTS) * len(FP)}, not earned {nfp}")
print(f"pathway: {nel} of {len(ELEMENTS)} elements break at least one step; dispositions seen: {res['dispositions']}")
print(f"judge against plain arithmetic of both readings: {disagree} disagreements; {round(time.time() - t0)} s")
json.dump(res, open(HERE / "yeast_doubted_arrows_results.json", "w"), indent=1)
