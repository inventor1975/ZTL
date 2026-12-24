# Which arrows does the paper's own data pin down? The arrows were read from a picture, so this matters: for every element
# removed, are Table 1 (fixed points with basins) and Table 2 (pathway) still reproduced? Plain arithmetic of eq. 1.
import itertools, json, pathlib
from collections import Counter
HERE = pathlib.Path(__file__).resolve().parent
D = json.load(open(HERE / "yeast_li2004.json")); N = D["nodes"]
def net(drop=None):
    W = {n: {} for n in N}; Y = set(D["yellow"])
    for kind, w in (("green", 1), ("red", -1)):
        for e in D[kind]:
            if drop != (kind, e): a, b = e.split(">"); W[b][a] = w
    if drop and drop[0] == "yellow": Y.discard(drop[1])
    return W, Y
def step(s, W, Y):
    v = dict(zip(N, s)); out = []
    for n in N:
        t = sum(w * v[a] for a, w in W[n].items()); out.append(1 if t > 0 else 0 if t < 0 else (0 if n in Y else v[n]))
    return tuple(out)
def tables(W, Y):
    basin = Counter(); cyc = 0
    for s in itertools.product((0, 1), repeat=len(N)):
        seen = set()
        while s not in seen: seen.add(s); s = step(s, W, Y)
        if step(s, W, Y) == s: basin[s] += 1
        else: cyc += 1
    P = [tuple(map(int, r)) for r in D["table2_pathway"]]
    return sorted(([b, "".join(map(str, s))] for s, b in basin.items()), reverse=True), cyc, all(step(P[k], W, Y) == P[k + 1] for k in range(len(P) - 1))
want = sorted(D["table1_fixed_points"], reverse=True); G1 = "00001000100"
t1, cyc, t2 = tables(*net()); assert t1 == want and t2 and cyc == 0
out = {}
for drop in [("green", e) for e in D["green"]] + [("red", e) for e in D["red"]] + [("yellow", n) for n in D["yellow"]]:
    t1, cyc, t2 = tables(*net(drop)); g1 = dict((s, b) for b, s in t1).get(G1, 0)
    out[f"{drop[0]} {drop[1]}"] = {"table1_equal": t1 == want, "table2_equal": t2, "fixed_points": len(t1), "states_in_cycles": cyc, "G1_basin": g1}
    print(f"{drop[0]:6s} {drop[1]:12s} Table 1 {'same' if t1 == want else 'DIFFERS'} | Table 2 {'same' if t2 else 'DIFFERS'} | fixed points {len(t1)} | states in cycles {cyc} | G1 basin {g1}")
both = [k for k, v in out.items() if v["table1_equal"] and v["table2_equal"]]
print("elements whose removal leaves BOTH tables unchanged:", both or "none")
print("G1 basin after removal: min", min(v["G1_basin"] for v in out.values()), "max", max(v["G1_basin"] for v in out.values()),
      "| removals with G1 basin >= 1764:", sum(v["G1_basin"] >= 1764 for v in out.values()), "| G1 lost:", sum(v["G1_basin"] == 0 for v in out.values()))
json.dump(out, open(HERE / "yeast_arrows_pinned_results.json", "w"), indent=1)
