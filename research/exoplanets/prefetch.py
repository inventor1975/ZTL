# Parallel download of TESS light curves into the HDD cache used by stage_b (no judging here).
# usage: prefetch.py LIST_OF_TICS WORKERS     (one TIC per line; already cached TICs are skipped)
import os, signal, sys, time, pathlib
from multiprocessing import Pool
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import stage_b_lightcurve as B

def _timeout(*_):
    raise TimeoutError("MAST did not answer in 600 s")

def one(tic):
    # a per-target time limit: on 2026-12-09 00:15 MAST stopped answering and all 16 workers hung on their sockets
    # (no timeout in the client); a stuck target now fails, is logged, and is not cached, so a re-run fetches it again
    signal.signal(signal.SIGALRM, _timeout); signal.alarm(600)
    t0 = time.time()
    try:
        r = B.load_lc(tic)
        return tic, "ok" if r else "empty", round(time.time() - t0, 1)
    except Exception as e:
        return tic, f"error:{type(e).__name__}:{e}"[:200], round(time.time() - t0, 1)
    finally:
        signal.alarm(0)

if __name__ == "__main__":
    tics = [x for x in open(sys.argv[1]).read().split() if not os.path.exists(f"{B.CACHE}/{x}.npz")]
    print(f"to fetch: {len(tics)}", flush=True)
    with Pool(int(sys.argv[2])) as p:
        for i, (tic, st, dt) in enumerate(p.imap_unordered(one, tics), 1):
            print(f"{i}/{len(tics)} {tic} {st} {dt}s", flush=True)
