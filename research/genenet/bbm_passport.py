# The passport of the ZTL judge over the open library of Boolean models (Biodivine Boolean Models, github.com/sybila/
# biodivine-boolean-models, commit recorded in the results file). For every model within reach and every setting
# of its inputs:
#   JUDGE  one document: inputs verified / refuted, every other name DEFINED by its rule -> the passport
#          (what is grounded, and for the first undetermined components: how many classical models, what period).
#   PLAIN  the same rules evaluated by this file's own reader: all fixed points, component by component.
#   CHECKS (a) a name the passport grounds has that value in every plain fixed point;
#          (b) a component the passport counts has that many plain models in the grounded surroundings;
#          (c) a PARADOX component at the top means: plain finds no fixed point at all.
# Reach: the passport enumerates a component's models one by one, so the largest cyclic component is capped (CAP) and
# so is the number of inputs (INS: 2^inputs settings). A document that takes longer than SECONDS is recorded, not waited for.
# Run:  GENENET_BASE=... ~/bin/heavy -m 3G --cores 1 python3 research/genenet/bbm_passport.py [CAP] [INS]
import itertools, json, os, pathlib, signal, subprocess, sys, time
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE)); sys.path.insert(0, str(HERE.parents[1]))
import bnet, zfl
CAP = int(sys.argv[1]) if len(sys.argv) > 1 else 12
INS = int(sys.argv[2]) if len(sys.argv) > 2 else 6
SECONDS, MAXFP = 30, 20000
ROOT = os.environ.get("GENENET_BASE", os.path.expanduser("~/genenet")) + "/bbm"

class Slow(Exception): pass
def _alarm(*_): raise Slow()
signal.signal(signal.SIGALRM, _alarm)

def plain_fixed_points(rules, comps, env):
    """all fixed points given the inputs, built component by component (components come dependencies-first)"""
    sols = [dict(env)]
    for c in comps:
        nxt = []
        for v in sols:
            for bits in itertools.product((False, True), repeat=len(c)):
                w = dict(v); w.update(zip(c, bits))
                if all(bnet.value(rules[n], w) == w[n] for n in c): nxt.append(w)
            if len(nxt) > MAXFP: return None
        sols = nxt
        if not sols: break
    return sols

def component_count(rules, c, env):
    k = 0
    for bits in itertools.product((False, True), repeat=len(c)):
        w = dict(env); w.update(zip(c, bits))
        k += all(bnet.value(rules[n], w) == w[n] for n in c)
    return k

census = json.load(open(HERE / "bbm_census.json"))
todo = [r["model"] for r in sorted(census, key=lambda r: (r["largest"] + r["inputs"], r["model"])) if r["largest"] <= CAP and r["inputs"] <= INS]   # cheap ones first
OUT = HERE / f"bbm_passport_results_cap{CAP}_in{INS}.json"
commit = subprocess.run(["git", "-C", ROOT, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
out = {"library_commit": commit, "cap": CAP, "inputs_cap": INS, "seconds": SECONDS, "models": {}}
t0 = time.time(); tot = {"settings": 0, "slow": 0, "refused": 0, "disagree": 0, "no_fixed_point": 0, "paradox_seen": 0}
for mi, d in enumerate(todo):
    rules, inputs = bnet.load(f"{ROOT}/models/{d}/model.bnet")
    comps = bnet.components(rules)
    TXT = {n: bnet.text(t) for n, t in rules.items()}
    rec = {"vars": len(rules), "inputs": len(inputs), "settings": 0, "slow": 0, "refused": 0, "disagree": [],
           "fixed_points": {}, "kinds": {}, "no_fixed_point_settings": 0, "top_paradox_settings": 0}
    for bits in itertools.product((False, True), repeat=len(inputs)):
        env = dict(zip(inputs, bits)); rec["settings"] += 1
        rows = [{"name": n, "status": "verified" if b else "refuted", "ground": "the-input-setting", "means": "an input"} for n, b in env.items()]
        for n, t in rules.items():
            if bnet.names(t): rows.append({"name": n, "status": "defined", "ground": TXT[n], "means": "a node"})
            else: rows.append({"name": n, "status": "verified" if bnet.value(t, {}) else "refuted", "ground": "a-constant-rule", "means": "a node"})
        first = next(iter(rules))
        try:
            signal.alarm(SECONDS); r = zfl.run({"rows": rows, "claim": f"{first} | ~{first}"}); signal.alarm(0)
        except Slow:
            rec["slow"] += 1; continue
        finally: signal.alarm(0)
        if not r.get("ok"):
            rec["refused"] += 1; rec.setdefault("refusal", [i.get("code") for i in r.get("issues", []) if i.get("level") == "error"][:3]); continue
        rep = r["report"]; pr = rep.get("passport_rows") or {}; pp = rep.get("passport") or []
        fps = plain_fixed_points(rules, comps, env)
        if fps is None: rec["fixed_points"]["too many"] = rec["fixed_points"].get("too many", 0) + 1; continue
        k = len(fps); rec["fixed_points"][str(k)] = rec["fixed_points"].get(str(k), 0) + 1
        rec["no_fixed_point_settings"] += (k == 0)
        # every name the least fixed point settles, whatever the kind of its component (a component can be settled in part)
        grounded = {n: v["value"] == "T" for n, v in pr.items() if v.get("value") in ("T", "F")}
        for n, val in grounded.items():                                              # (a)
            if any(fp[n] != val for fp in fps): rec["disagree"].append(["a", "".join(str(int(b)) for b in bits), n])
        top_paradox = False
        for c in pp:
            kind = c["kind"]; rec["kinds"][kind] = rec["kinds"].get(kind, 0) + 1
            if kind not in ("PARADOX", "INTRINSIC", "UNDERDETERMINED"): continue
            want = 0 if kind == "PARADOX" else 1 if kind == "INTRINSIC" else int(c["detail"].split()[0])
            base = dict(env); base.update({n: v for n, v in grounded.items() if n not in c["component"]})
            if set().union(*(bnet.names(rules[n]) for n in c["component"])) - set(c["component"]) - set(base):
                rec["disagree"].append(["b-surroundings", "".join(str(int(b)) for b in bits), c["component"][:3]]); continue
            got = component_count(rules, c["component"], base)                       # (b)
            if got != want: rec["disagree"].append(["b", "".join(str(int(b)) for b in bits), c["component"][:3], want, got])
            if kind == "PARADOX":
                top_paradox = True
                if k != 0: rec["disagree"].append(["c", "".join(str(int(b)) for b in bits), k])   # (c)
        rec["top_paradox_settings"] += top_paradox
    out["models"][d] = rec
    for a, b in (("settings", "settings"), ("slow", "slow"), ("refused", "refused")): tot[a] += rec[b]
    tot["disagree"] += len(rec["disagree"]); tot["no_fixed_point"] += rec["no_fixed_point_settings"]; tot["paradox_seen"] += rec["top_paradox_settings"]
    print(f"{mi + 1}/{len(todo)} {round(time.time() - t0)}s {d[:58]:58s} settings {rec['settings']:3d} fp {rec['fixed_points']} none {rec['no_fixed_point_settings']} "
          f"paradox {rec['top_paradox_settings']} slow {rec['slow']} refused {rec['refused']} DISAGREE {len(rec['disagree'])}", flush=True)
    json.dump(out, open(OUT, "w"), indent=0)
out["totals"] = tot; json.dump(out, open(OUT, "w"), indent=0)
print("TOTAL", len(todo), "models;", tot, f"; {round(time.time() - t0)} s")
