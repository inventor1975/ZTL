#!/usr/bin/env python3
"""Pass 5 of the stepwise grounding: the judge, ONCE. Its verdict is the result; nothing is re-laid after it.

    judge.py <work dir with docs.json>      -> verdicts.json + one line per document
"""
import json, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[3]))
import zfl  # noqa: E402

work = pathlib.Path(sys.argv[1])
out = []
for d in json.loads((work / "docs.json").read_text()):
    r = zfl.run(d["doc"])
    j = (r.get("report") or {}).get("judge", {}) if r.get("ok") else {}
    deg = ((r.get("report") or {}).get("degree") or {}) if r.get("ok") else {}
    row = {"question": d["question"], "reading": d.get("reading"), "ok": r.get("ok"),
           "disposition": j.get("disposition"), "verdict": j.get("verdict"), "dirty": j.get("dirty"),
           "why": j.get("why"), "degree": deg or None,
           "refused": None if r.get("ok") else [i for i in r.get("issues", []) if i.get("level") == "error"]}
    out.append(row)
    print(f"{(row['disposition'] or 'REFUSED'):18} {row['verdict'] or '':3} {str(row['dirty'] or ''):30} | "
          f"{d['question'][:70]}{' / ' + d['reading'][:30] if d.get('reading') else ''}")
(work / "verdicts.json").write_text(json.dumps(out, ensure_ascii=False, indent=1))
