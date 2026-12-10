# Scores stage_a verdicts against the TFOPWG dispositions (read ONLY here, after the judge has written its file).
# Planets = CP (confirmed) + KP (known planet); FP = astrophysical false positive; FA = false alarm; PC/APC = undecided.
import csv, json, collections, os
BASE = os.environ.get("EXOPLANETS_BASE", os.path.expanduser("~/exoplanets"))  # the data folder, outside the repository
SRC = f"{BASE}/data/toi_2026-12-08.csv"
V = {j["toi"]: j["rules"] for j in map(json.loads, open(f"{BASE}/stage_a_verdicts.jsonl"))}
bad_v = collections.Counter(v for r in V.values() for v in r.values())
assert set(bad_v) <= {"EARNED", "REFUTED", "OPEN"}, f"unexpected dispositions: {bad_v}"
print("dispositions:", dict(bad_v))
lab = {t["TOI"]: t["TFOPWG Disposition"] for t in csv.DictReader(open(SRC))}
group = lambda d: {"CP": "planet", "KP": "planet", "FP": "FP", "FA": "FA"}.get(d, "undecided")
RULESETS = {"L1 size": ["L1_size"], "L2 dur e<=0": ["L2_duration_e0.0"], "L2 dur e<=0.5": ["L2_duration_e0.5"],
            "L2 dur e<=0.9": ["L2_duration_e0.9"], "L1 + L2(e<=0.5)": ["L1_size", "L2_duration_e0.5"]}
for name, keys in RULESETS.items():
    c, n, app = collections.Counter(), collections.Counter(), collections.Counter()
    for toi, rules in V.items():
        g = group(lab[toi]); n[g] += 1
        if any(k in rules for k in keys): app[g] += 1
        if any(rules.get(k) == "REFUTED" for k in keys): c[g] += 1
    print(f"{name:16s} REFUTED: planets {c['planet']}/{app['planet']} (of {n['planet']}) | FP {c['FP']}/{app['FP']} (of {n['FP']})"
          f" | FA {c['FA']}/{n['FA']} | undecided {c['undecided']}/{app['undecided']} (of {n['undecided']})")
bad = [(t, lab[t], r) for t, r in V.items() if group(lab[t]) == "planet" and "REFUTED" in r.values()]
print("planets refuted by any rule:", len(bad))
for b in bad[:30]: print("  ", b)
