# -*- coding: utf-8 -*-
"""
Every number in the warrant-containment note, checked against the code.

The note is a document; the probes are the measurement. Between them sits the
oldest hole in this corpus, named in KNOWN-LIMITS: numbers can be re-measured
and match while the sentence interpreting them is false. This file closes the
half that can be closed — it takes each figure quoted in the note and demands
that a program still print it.

It does NOT read the prose around the figures. A note whose numbers are right
and whose claims are wrong would pass here, and that ceiling is exactly where
Frege's mistake lived.

Run:  python3 inventory/note_claims.py
"""
import concurrent.futures
import os
import time
import pathlib
import re
import subprocess
import sys

_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NOTE = os.path.join(_ROOT, "publications", "warrant-containment", "warrant-containment-note.md")
# The second note, written for a different reader and made of the material
# that survived adversarial review. Same rule: nothing in it may be a figure
# no program prints.
LEDGER_NOTE = os.path.join(_ROOT, "publications", "ledger-of-grounds", "ledger-of-grounds-note.md")
LEDGER_CLAIMS = [
    ("zbook.py", "the bracket, with its width",
     "plain-deed             [1, 1]   <- zero width: nothing taken on trust"),
    ("zbook.py", "the naming assumption is printed with its names",
     "ASSUMED, and unverifiable: the 4 external names below denote 4"),
    ("zbook.py", "a coincidence is priced without being resolved",
     "if inv-17 and invoice-17 are one paper: 2 + 2 -> 4"),
    ("zbook.py", "two orders under one commander",
     "mission.advance  both grounds are authority"),
    ("zbook.py", "two photographs from one camera",
     "survey.width    both grounds are evidence"),
    ("zbook.py", "metres against roubles is refused",
     "cannot compare 'RUB' with 'm2'"),
    # The Debian entry was dropped when the note was rewritten around the
    # ProvSQL measurement: §3's dependency-graph material went with it and
    # lives on in warrant-containment-note.md. A claim nobody makes must not
    # be checked, or a green line starts meaning less than it says.
    #
    # The measured ProvSQL figures below cannot be re-run in CI — no Postgres
    # there — so they are checked against probe_provenance.py, which prints
    # the same numbers and IS run. db/provsql_ledger.sql is the transcript.
    ("probe_provenance.py", "question 7 answered exactly",
     "expected(sum(amount))` = 2000"),
    ("probe_provenance.py", "the zero-width bounds of §4",
     "[0.99, 0.99]"),
    ("probe_provenance.py", "both ends computable there — §4.1",
     "0.99 and 0.90"),
    ("probe_provenance.py", "EUR added to hours without complaint",
     "returned 2040"),
]

# (probe, what the note says, the substring that must appear in the output)
CLAIMS = [
    ("probe_ledger.py", "plain SQL answers 2", "ANSWERS          2"),
    ("probe_ledger.py", "answers 3 wrongly", "ANSWERS WRONGLY  3"),
    ("probe_ledger.py", "cannot express 3", "CANNOT EXPRESS   3"),
    ("probe_assertions.py", "5 of 20 need a warrant", "5 of 20"),
    ("probe_assertions.py", "completeness reaches no ledger", "NEITHER 2   of 12"),
    ("probe_failures.py", "2 touches of eight", "TOUCHES   2 of 8"),
    ("probe_failures.py", "4 out of eight", "OUT       4 of 8"),
    ("probe_failures.py", "Wirecard would print EARNED",
     "Wirecard would have printed EARNED"),
    ("probe_system_errors.py", "1 caught, 1 only if declared, 1 not",
     "CAUGHT 1 of 3   CAUGHT ONLY IF DECLARED 1"),
    ("probe_system_errors.py", "Mars is a reconstruction, not a catch",
     "SO THE CATCH IS A RECONSTRUCTION, NOT A CATCH"),
    ("probe_system_errors.py", "no unit on the source returns EARNED",
     "disposition : EARNED   <- the wrong answer"),
    ("probe_system_errors.py", "the Mars units refusal",
     "cannot compare 'lbf' with 'N'"),
    ("probe_system_errors.py", "the Whale formula earns",
     "the formula as WRITTEN   -> EARNED"),
    ("probe_topology.py", "random-local threshold 90%", "random-local"),
    ("probe_topology.py", "hierarchy threshold 75%", "hierarchy"),
    ("probe_containment.py", "the commander costs everything",
     "THE COMMANDER    -> 100,000 of 100,000 fall"),
    # NO HOST-SPECIFIC FIGURES. probe_real reads whatever machine it runs
    # on, so `A_crit = 0.868` is this author's laptop and not a fact. It was
    # pinned here and turned CI red for measuring a different computer
    # correctly. Only the shape is checked.
    ("probe_real.py", "the real graph is measured, not assumed",
     "figures are this host's"),
    ("probe_sensitivity.py", "no containment at real parameters", "BOTH REAL"),
    ("probe_sensitivity.py", "density is not the dial",
     "ANOTHER CONCLUSION WRITTEN BEFORE THE TABLE"),

    ("probe_variance.py", "r* median 0.725 across ten seeds",
     "median 0.725"),
    ("probe_variance.py", "q* median 0.35 across ten seeds",
     "q*  hidden correlation tolerated       median 0.35"),
    ("probe_variance.py", "A_crit constant across seeds",
     "A_crit, 1 root                         median 1        constant"),
    # Was "r and q are one crossing" / "ONE NUMBER, NOT TWO". That claim was
    # refuted on 2026-08-17: the two crossings coincide only at the sweep's own
    # 0.05 step and separate by 0.04 at 0.01. The marker now holds the GAP, so
    # the stronger claim cannot return without turning this stand red.
    ("probe_criterion.py", "the r*/q* identity holds only at the coarse grid",
     "<- the gap the grid hid"),
    ("probe_topology.py", "no threshold against a chosen target",
     "THE THRESHOLD IS AN ARTEFACT OF WHERE YOU AIM"),
    ("probe_roots.py", "closed forms, not measurements",
     "READ THESE AS ARITHMETIC, NOT AS MEASUREMENTS"),
    ("probe_criterion.py", "the minimum does not govern",
     "The minimum does not determine C"),
    ("probe_classes.py", "four dimensions raise r* to 0.75",
     "four (plus shared model and sensor)    r* = 0.75"),
    ("probe_classes.py", "A_crit is the authority root",
     "A_crit = 1.000, from authority root"),
    ("probe_roots.py", "one root costs everything",
     "1 authority root                   A_crit = 1.000"),
    ("probe_roots.py", "shared upstream costs everything",
     "3 roots, SHARED upstream           A_crit = 1.000"),
    ("probe_blindspot.py", "direction holds per kind of edge",
     "THE DIRECTION HOLDS FOR THIS KIND OF EDGE"),
    ("probe_blindspot.py", "a hidden alternative is pessimistic",
     "THE OTHER KIND OF MISSING EDGE"),
    ("probe_blindspot.py", "the magnitude did not",
     "THE MAGNITUDE DID NOT REPRODUCE"),
    ("probe_currentness.py", "the window is the lag",
     "blind steps == update lag, exactly"),
    ("probe_currentness.py", "a prediction refuted",
     "A PREDICTION OF MINE, REFUTED BY ITS OWN TABLE"),
    ("probe_gate.py", "the gate leaks", "CONTAINS A FAILURE OF MY OWN"),
    ("probe_gate.py", "reliance, not permission",
     "may continue to TREAT its current warrant as satisfying the"),
]

# Figures the note prints in prose or tables, each of which must appear
# somewhere in the named probe's output exactly as written.
FIGURES = [
    ("probe_topology.py", ["95,041", "20,840", "95,081", "194", "33,943"]),
    ("probe_containment.py", ["4,102", "29,391", "3,793", "20,099", "99,992"]),
    ("probe_roots.py", ["0.117"]),
    ("probe_blindspot.py", ["0.089", "0.086", "0.064", "+0.004", "+0.025"]),
    ("probe_gate.py", ["66.0%", "270", "170"]),

    ("probe_sensitivity.py", ["0.926", "0.994", "0.719", "0.013"]),
    ("probe_variance.py", ["0.725", "0.117"]),
]


def out(probe):
    return _OUTPUTS[probe]


def _cached(script):
    """Inside run_all the pool has just run every probe and zbook.py as stands and kept their output
    (ZTL_SUITE_OUT, 2026-10-04): read it instead of running the same program a second time."""
    d = os.environ.get("ZTL_SUITE_OUT")
    path = os.path.join(d, script.replace("/", "__") + ".out") if d else None
    if path and os.path.exists(path):
        with open(path, encoding="utf-8") as fh:
            return fh.read()
    return None


def _run(probe):
    got = _cached("db/" + probe)
    if got is not None:
        return probe, got
    r = subprocess.run([sys.executable, os.path.join(_ROOT, "db", probe)],
                       capture_output=True, text=True, timeout=1800)
    return probe, r.stdout + r.stderr


_ZBOOK = []


def _zbook_out():
    if not _ZBOOK:                              # once per run (it was run twice), from the cache when there
        got = _cached("zbook.py")
        if got is None:
            r = subprocess.run([sys.executable, os.path.join(_ROOT, "zbook.py")],
                               capture_output=True, text=True, timeout=900)
            got = r.stdout + r.stderr
        _ZBOOK.append(got)
    return _ZBOOK[0]


def _run_all_probes():
    """EVERY probe, ONCE, IN PARALLEL. This file used to shell out per claim
    and per figure, sequentially, so its wall time was the SUM of fifteen
    probes — about eight minutes, most of it spent re-running the same
    programs. They are independent processes; the wait is not.

    The cache also matters for correctness, not only speed: a checker that
    ran a probe twice could in principle compare a claim against one run and
    a figure against another."""
    names = sorted(f.name for f in pathlib.Path(_ROOT, "db").glob("probe_*.py"))
    with concurrent.futures.ThreadPoolExecutor(
            # ZTL_JOBS caps this pool too (MEASURED 2026-12-31: its 8 `lean` beside three other stands passed a 3 GB cap)
            max_workers=max(1, min(8, int(os.environ.get("ZTL_JOBS", "8")), len(names)))) as ex:
        return dict(ex.map(_run, names))


_OUTPUTS = {}


def main():
    print("=" * 72)
    print("NOTE CLAIMS — every figure in the note, demanded back from the code")
    print("=" * 72)
    global _OUTPUTS
    t0 = time.perf_counter()
    _OUTPUTS = _run_all_probes()
    text = open(NOTE, encoding="utf-8").read()
    bad = []
    print(f"\n  {len(_OUTPUTS)} probes run in parallel, "
          f"{time.perf_counter() - t0:.0f}s wall")

    print(f"\n  the note: {len(text):,} characters, "
          f"{len(text.splitlines())} lines")

    print("\n  1. CLAIMS")
    for probe, said, marker in CLAIMS:
        ok = marker in out(probe)
        print(f"     [{'OK ' if ok else 'BAD'}] {said}")
        if not ok:
            bad.append((probe, said, marker))

    print("\n  2. FIGURES PRINTED IN THE NOTE")
    for probe, figs in FIGURES:
        for f in figs:
            in_note, in_code = f in text, f in out(probe)
            ok = (not in_note) or in_code
            print(f"     [{'OK ' if ok else 'BAD'}] {f:>10}  "
                  f"note={'y' if in_note else 'n'} "
                  f"code={'y' if in_code else 'n'}  ({probe})")
            if not ok:
                bad.append((probe, f, "figure in note, absent from output"))

    print("\n  3. THE SECOND NOTE — the ledger of grounds")
    ltext = open(LEDGER_NOTE, encoding="utf-8").read()
    for probe, said, marker in LEDGER_CLAIMS:
        src = out(probe) if probe.startswith("probe_") else _zbook_out()
        ok = marker in src
        print(f"     [{'OK ' if ok else 'BAD'}] {said}")
        if not ok:
            bad.append((probe, said, marker))

    print("\n  4. ORPHAN FIGURES — numbers in the note that no probe prints")
    print("     Added after an adversarial review found `C = 0.789`, a figure")
    print("     no program produces, and `52,000` where the probe prints")
    print("     59,716. The checker above could not catch either: it looks")
    print("     for figures it was TOLD about. This scan goes the other way,")
    print("     from the note outward, and needs no list.")
    # EVERY probe, not only the cited ones. The first version scanned the
    # probes named in the lists above, so a figure taken from an uncited run
    # looked like a fabrication — which is the same class of false alarm as
    # the false assurance this scan was added to remove.
    every = "\n".join(_OUTPUTS.values()) + "\n" + _zbook_out()
    # numbers as a reader meets them: 0.789, 59,716, 95,041, 66.0%
    nums = set(re.findall(r"(?<![\w.])\d{1,3}(?:,\d{3})+(?![\w.])|"
                          r"(?<![\w,])\d+\.\d+(?![\w])", text))
    # figures that belong to the prose rather than to a run: section
    # references, standard numbers, and figures the note explicitly marks as
    # DERIVED or as SUPERSEDED. Every entry is a decision to exempt something,
    # so each carries its reason and the list is printed — an exemption a
    # reader cannot see is a hole in the instrument rather than a setting.
    PROSE_EXEMPT = {
        "61508": "IEC standard number, not a measurement",
        "10.5281": "Zenodo DOI prefix — an identifier, not a measurement",
        "1.4": "quoted from a cited source",
        # NO VERSION STRINGS HERE ANY MORE. "16.10" sat on this list as a
        # harmless version string for six hours, and the version was wrong —
        # this machine runs 16.14 and never ran 16.10. An exemption added to
        # silence a false alarm is exactly where a real one hides. Versions now
        # live in probe_provenance.MEASURED_ON, which is PRINTED, so the scan
        # sees them like any other figure and provsql_ledger.sql contradicts
        # the record on any machine that has moved on.
        # Quoted BY the notes as figures that moved when a database was
        # installed on the measuring host. They are the evidence for the
        # paragraph that explains why the surrounding column is given in
        # bands, so they must be present and must NOT match a current run.
        "0.868": "superseded host figure, quoted as superseded",
        "2,444": "superseded host figure, quoted as superseded",
        "12,266": "superseded host figure, quoted as superseded",
        # HOST FIGURE, and the exemption is the honest move rather than a
        # patch over a hole. `9.9%` (note §3.2) is printed — by
        # `db/probe_real.py`, as `100 * any_alt / n` over whatever
        # `/var/lib/dpkg/status` the run finds. It was flagged as an orphan
        # because the check compares against pinned run OUTPUT, and this
        # probe's numbers are deliberately not pinned (see the entry above:
        # "NO HOST-SPECIFIC FIGURES"), so no run text ever carries it.
        # Diagnosed 2026-08-28; my first reading — "no program prints it" —
        # was wrong, and wrong in a specific way worth recording: I grepped
        # for the literal, and the figure is COMPUTED.
        "9.9": "host figure from probe_real (per-node share), quoted as measured",
    }
    PROSE_OK = set(PROSE_EXEMPT) | {f"{a}.{b}" for a in range(1, 8)
                                    for b in range(0, 10)}
    lnums = set(re.findall(r"(?<![\w.])\d{1,3}(?:,\d{3})+(?![\w.])|"
                           r"(?<![\w,])\d+\.\d+(?![\w])", ltext))
    nums |= lnums
    orphans = sorted(n for n in nums
                     if n not in PROSE_OK and n not in every
                     and n.replace(",", "") not in every)
    for n in orphans:
        print(f"     [ORPHAN] {n}")
    if not orphans:
        print("     none — every figure in the note appears in some run,")
        print("     except these, exempted deliberately and visibly:")
        for n, why in sorted(PROSE_EXEMPT.items()):
            print(f"       {n:>8}  {why}")
    else:
        bad.append(("(note)", f"{len(orphans)} orphan figure(s)", str(orphans)))

    print("\n  5. WHAT THIS DOES NOT CHECK")
    print("     The prose, and whether a figure MEANS in the note what it")
    print("     meant in the run. `0.117` passed for a day while the note")
    print("     called it a measurement and the model was deterministic.")
    print("     A number can be present, correct, and still misdescribed.")
    print("     Beyond that: a note whose figures are right and whose claims")
    print("     are wrong passes here — the ceiling named in KNOWN-LIMITS,")
    print("     and the place Frege's mistake lived. This file closes the")
    print("     half that can be closed by machine and says so rather than")
    print("     letting a green line imply the other half.")

    if bad:
        print(f"\n  RED: {len(bad)} claim(s) no longer supported:")
        for p, s, m in bad:
            print(f"     {p}: {s}  (missing: {m!r})")
        return 1
    # Both lists, because the headline counted only CLAIMS and the ledger
    # note's checks were done and then not reported — a green line that
    # understates itself is the same class of fault as one that overstates.
    print(f"\nNOTE CLAIMS GREEN — {len(CLAIMS)} + {len(LEDGER_CLAIMS)} claims "
          f"and {sum(len(f) for _p, f in FIGURES)} figures still printed by "
          f"the code.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
