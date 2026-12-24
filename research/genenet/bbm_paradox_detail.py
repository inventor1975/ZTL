# For chosen models: under which input settings is there no fixed point, and which component does the passport call PARADOX?
import itertools, json, os, pathlib, sys
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE)); sys.path.insert(0, str(HERE.parents[1]))
import bnet, zfl
ROOT = os.environ.get("GENENET_BASE", os.path.expanduser("~/genenet")) + "/bbm/models"
want = sys.argv[1:]
for d in sorted(os.listdir(ROOT)):
    if d[4:7] not in want: continue
    rules, inputs = bnet.load(f"{ROOT}/{d}/model.bnet"); print(d, "| inputs:", inputs)
    for bits in itertools.product((False, True), repeat=len(inputs)):
        rows = [{"name": n, "status": "verified" if b else "refuted", "ground": "the-input-setting", "means": "an input"} for n, b in zip(inputs, bits)]
        for n, t in rules.items():
            rows.append({"name": n, "status": "defined", "ground": bnet.text(t), "means": "a node"} if bnet.names(t) else
                        {"name": n, "status": "verified" if bnet.value(t, {}) else "refuted", "ground": "a-constant-rule", "means": "a node"})
        first = next(iter(rules)); r = zfl.run({"rows": rows, "claim": f"{first} | ~{first}"})
        rep = r["report"]; pr = rep.get("passport_rows") or {}
        settled = {n: v["value"] for n, v in pr.items() if v["value"] in ("T", "F")}
        for c in rep.get("passport") or []:
            if c["kind"] in ("PARADOX", "INTRINSIC", "UNDERDETERMINED"):
                print("   inputs", "".join(str(int(b)) for b in bits), c["kind"], c["detail"][:60], "| component:", [n for n in c["component"]][:14])
        on = sorted(n for n, v in settled.items() if v == "T" and n not in inputs)
        print("   inputs", "".join(str(int(b)) for b in bits), f"settled {len(settled)} of {len(rules) + len(inputs)}; settled ON:", on[:16])
