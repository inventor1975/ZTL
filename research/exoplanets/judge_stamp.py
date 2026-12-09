# Which judge produced a verdict file: sha256 of zfl.py and the ZTL commit it ran from, written beside the file
# (<verdicts>.judge.json). A verdict is only reproducible against the judge that gave it.
import hashlib, json, pathlib, subprocess, time
ROOT = pathlib.Path(__file__).resolve().parents[2]

def stamp(out_path):
    zfl = ROOT / "zfl.py"
    head = subprocess.run(["git", "-C", str(ROOT), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    dirty = subprocess.run(["git", "-C", str(ROOT), "status", "--porcelain", "--", "zfl.py"], capture_output=True, text=True).stdout.strip()
    rec = {"zfl_sha256": hashlib.sha256(zfl.read_bytes()).hexdigest(), "ztl_commit": head, "zfl_modified": bool(dirty),
           "written": time.strftime("%Y-%m-%d %H:%M:%S %Z")}
    json.dump(rec, open(f"{out_path}.judge.json", "w"), indent=1)
    return rec
