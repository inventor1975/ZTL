# What is in the library and what is within reach of the passport (which enumerates a component's models one by one).
import json, os, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import bnet
BASE = os.environ.get("GENENET_BASE", os.path.expanduser("~/genenet")) + "/bbm/models"
rows, failed = [], []
for d in sorted(os.listdir(BASE)):
    try:
        rules, inputs = bnet.load(f"{BASE}/{d}/model.bnet")
        comps = bnet.components(rules)
        cyc = [c for c in comps if len(c) > 1 or c[0] in bnet.names(rules[c[0]])]
        rows.append({"model": d, "vars": len(rules), "inputs": len(inputs), "largest": max((len(c) for c in cyc), default=0),
                     "cyclic_components": len(cyc), "constants": sum(1 for t in rules.values() if not bnet.names(t))})
    except Exception as e: failed.append((d, repr(e)[:120]))
print("models read:", len(rows), "| failed:", len(failed)); [print("  FAILED", *f) for f in failed[:10]]
def n(f): return sum(1 for r in rows if f(r))
for cap in (12, 16, 20):
    for ins in (4, 8, 12): print(f"largest cyclic component <= {cap} and inputs <= {ins}: {n(lambda r: r['largest'] <= cap and r['inputs'] <= ins)}")
print("no cyclic component at all:", n(lambda r: r["largest"] == 0), "| no inputs:", n(lambda r: r["inputs"] == 0))
json.dump(rows, open(pathlib.Path(__file__).resolve().parent / "bbm_census.json", "w"), indent=0)
