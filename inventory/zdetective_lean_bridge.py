# -*- coding: utf-8 -*-
"""The answers of zdetective.py, handed to Lean (zjudge2lean.emit_detective): every outcome, both sources, random claims. Lean closes
every statement by `decide`, on the empty axiom list. The other side: an answer with one value changed is rejected.
(2027-01-01, the curator: the new instrument must hand over its proof at once, as the judge does.)"""
import os
import random
import re
import subprocess
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
_ROOT = os.path.dirname(_HERE)
sys.path.insert(0, _ROOT)

import zdetective                                        # noqa: E402
from zjudge2lean import emit_file, emit_detective        # noqa: E402
from ztljudge import _show                           # noqa: E402

LEAN = os.path.join(_ROOT, "lean")
GEN = os.path.join(LEAN, "gen")
PER_KIND = 14           # random claims for each (source, outcome)

NAMED = [("door", "key | pick", {"key": "F"}, "world:T"),
         ("lamp", "fuse & bulb", {"fuse": "T"}, "world:F"),
         ("lamp_verdict", "fuse & bulb", {"fuse": "T"}, "judge:F"),
         ("three_suspects", "a | b | c", {}, "world:T"),
         ("caught", "a & ~a", {}, "world:T"),
         ("liar", "L <-> ~L", {}, "world:T"),
         ("crocodile", "(R <-> M) & (M <-> ~R)", {}, "world:T"),
         ("curry", "(g <-> (g -> s)) & (s <-> s)", {}, "world:T"),
         ("the_mark_itself", "~~a & ~(a & a)", {}, "judge:T"),
         ("ten_suspects", " | ".join(f"p{i}" for i in range(10)), {}, "world:T"),       # the caps themselves
         ("ten_reads", "(a & ~a) | (b & ~b) | (c & ~c) | (d & ~d) | (e & ~e)", {}, "world:T"),
         ("six_marks", " & ".join(f"p{i}" for i in range(6)), {}, "judge:F"),
         ("clean_contradiction", "a & ~a", {"a": "T"}, "world:T")]


def grow(rng, n, names):
    if n == 1:
        x = rng.choice(names)
        return ("not", x) if rng.random() < .3 else x
    k = rng.randint(1, n - 1)
    return (rng.choice(("and", "or", "imp", "xor", "xnor")), grow(rng, k, names), grow(rng, n - k, names))


def sample():
    rng, kinds, out = random.Random(20270101), {}, []
    want = {(s, o) for s in zdetective.SOURCES for o in zdetective.OUTCOMES} - {("judge", "CHANGED BETWEEN READS")}
    while any(kinds.get(k, 0) < PER_KIND for k in want):
        phi = grow(rng, rng.randint(2, 6), "abcd"[:rng.randint(1, 4)])
        marks = {a: rng.choice("TFZZZ") for a in "abcd" if a in _show(phi)}
        source, result = rng.choice(zdetective.SOURCES), rng.choice("TF")
        k = source, zdetective.detective(phi, marks, result, source)["outcome"]
        if kinds.get(k, 0) < PER_KIND:
            kinds[k] = kinds.get(k, 0) + 1
            out.append((f"r{len(out)}", _show(phi), marks, f"{source}:{result}"))
    return out, kinds


def lean(text, name):
    os.makedirs(GEN, exist_ok=True)
    path = os.path.join(GEN, name)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    try:
        r = subprocess.run(["lake", "env", "lean", path], cwd=LEAN, capture_output=True, text=True, timeout=300)
    finally:
        os.remove(path)
    return r.returncode, r.stdout + r.stderr


def flip(text):
    """One recovered value, one exclusion or one 'could be' turned into its opposite in every namespace that has one."""
    text, n1 = re.subn(r"(theorem \S+_was_)([TF])( : .* → \S+(?: \S+\))? = )([TF])( := )",
                       lambda m: m[1] + m[2] + m[3] + ("F" if m[4] == "T" else "T") + m[5], text)
    return text, n1


def main():
    claims, kinds = sample()
    text, answers = emit_file(NAMED + claims, title="inventory/zdetective_lean_bridge.py")
    stated = len(re.findall(r"^theorem ", text, re.M))
    print(f"claims: {len(answers)} ({len(NAMED)} named, {len(claims)} random), statements: {stated}")
    for k in sorted(kinds):
        print(f"   {k[0]:5} {k[1]:22} {kinds[k]}")
    code, out = lean(text, "ZDetectiveBridge.lean")
    clean = out.count("does not depend on any axioms")
    if code or "error" in out or clean != stated:
        print(out[:3000])
        raise SystemExit(f"RED: Lean accepted {clean} of {stated}")
    print(f"ok  Lean accepted all {stated}, each on the empty axiom list")

    recovered = [c for c, r in zip(NAMED + claims, answers) if "RECOVERED" in r["outcome"]]
    bad, flips = flip(emit_file(recovered, title="sabotage")[0])
    code, out = lean(bad, "ZDetectiveSabotage.lean")
    refused = len(re.findall(r"error:", out))
    print(f"sabotage: {flips} recovered values turned over, {refused} refused by Lean")
    if not flips or refused != flips:
        print(out[:2000])
        raise SystemExit("RED: a false answer got through")
    print("caught")
    for what, args in (("a claim past the cap", ("x", " | ".join(f"p{i}" for i in range(12)), {}, "world:T")),
                       ("two inputs under one Lean name", ("x", "a_b | a-b", {}, "world:T"))):
        try:
            emit_detective(*args)
            raise SystemExit(f"RED: {what} was not refused")
        except ValueError:
            print("ok  refused:", what)
    print("ZDETECTIVE LEAN BRIDGE GREEN")


if __name__ == "__main__":
    main()
