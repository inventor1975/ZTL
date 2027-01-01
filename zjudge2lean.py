# -*- coding: utf-8 -*-
"""
zjudge2lean — the judge's verdict on a propositional claim, emitted as Lean theorems that Lean checks by `decide`
(2026-11-10; the curator: the stand, not its author, should produce the theorems).

The judge (ztljudge.judge) reads a formula under a marking and says a verdict (T/F), a grade (hereditary or not) and a
disposition (EARNED / REFUTED / ... CLASSICALLY TRUE / OPEN / ON CREDIT). This tool restates WHAT THE JUDGE SAID as Lean
statements about the core's own connectives (lean/ZTL.lean: V, znot, zand, zor, zimp, zxor, zxnor) and leaves the proof
to Lean's kernel: every statement is closed by `decide` (finite enumeration), so nobody writes a proof and nobody's
reasoning is trusted. If Lean rejects a statement, the judge and the core disagree — that is a finding, not a typo.

For a claim with dirty atoms d1..dk (marked Z, or unmarked) the statements are:
  verdict      phi(marking) = v            the ZTL value itself (dirty atoms read as Z; each occurrence of Z is read
                                           independently by the core's lift, exactly as the judge reads it)
  stable       ∀ d1..dk : Bool, phi = t    for EARNED (t = T) / REFUTED (t = F), with or without CLASSICALLY TRUE: the claim
                                           holds in every CLEANING of the dirty atoms, one value per atom at all its
                                           occurrences (note: the verdict v may differ from t — under Z the core can
                                           read F where every cleaning reads T; that gap is what "earned once
                                           verified" means)
  reach_T/F    ∃ cleaning with phi = T/F   for OPEN / ON CREDIT: the cleanings disagree, both outcomes are reachable
  outright     ∀ per-OCCURRENCE cleanings  EARNED / REFUTED without CLASSICALLY TRUE, a dirty atom occurring twice: it holds
                                           even if each occurrence is cleaned on its own
  not_outright ¬ ∀ per-occurrence ...      "... CLASSICALLY TRUE": some per-occurrence cleaning breaks it — stability is a
                                           real premise, and Lean confirms it is needed

MEASURED 2026-11-10: 300 random claims (4 atoms, depth 4, random markings; dispositions OPEN 156, ON CREDIT 55,
EARNED 34, REFUTED 22, UNEARNED, CLASSICALLY TRUE 17, UNEARNED, CLASSICALLY FALSE 16) -> 826 statements, Lean accepted all 826: the
judge and the core agree on every one.

LOOKING BACK (2027-01-01, the curator: the new instrument must hand over its Lean proof as the judge does). With `--observed`
the claim's RESULT is known from outside and zdetective.py says what the dirty inputs were; `emit_detective` restates that answer:
  possible       ∃ values, phi = r             the result can come out at all (so the statements below are not empty)
  a_was_x        ∀ values, phi = r → a = x     a recovered input ("pinned")
  a_not_x        ∀ values, phi = r → a ≠ x     a value struck out of an input that keeps more than one
  a_could_be_x   ∃ values, phi = r ∧ a = x     a value left standing: nothing was struck out for want of looking
  tie_i          ∀ values, phi = r → ¬(a = x ∧ b = y)      two values that exclude each other, or the filling ruled out
  no_trace       ∀ values, phi = r             the result comes out anyway and says nothing
  no_single_value, reads_give_it, read_i, moved_a, a_may_have_stayed      CHANGED BETWEEN READS, read by read
  impossible     ∀ …, phi ≠ r                  for the world also with every read on its own
A fact of the world ranges over T and F (Bool), a verdict of ZTL over the marks T, F, Z (V). Again `decide` closes all (an ∃
over the marks is given its filling, and Lean checks it): if Lean rejects one, zdetective.py and the core disagree. That the result is right is not proved: it is the premise.

Caps: at most 20 Boolean variables per statement (2^20 cases for decide); a claim above the cap is refused, never
truncated. A mark E (no subject) is refused: it has no Lean value here.

    python3 zjudge2lean.py --name trolley_pair --formula "(a -> b) & a" --mark a=T [--out lean/X.lean]
    python3 zjudge2lean.py --name door --formula "key | pick" --mark key=F --observed world:T
"""
from __future__ import annotations

import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import ztljudge as ZJ          # noqa: E402

CAP = 20
DETECTIVE_CAP = {"world": 10, "judge": 6}    # variables in one statement of emit_detective: 2^10 and 3^6 cases, several dozen statements
_OP = {"and": "zand", "or": "zor", "imp": "zimp", "xor": "zxor", "xnor": "zxnor"}


def _ident(a):
    """a Lean-safe identifier for an atom name"""
    s = re.sub(r"[^A-Za-z0-9_]", "_", a)
    return ("a_" + s) if not s or s[0].isdigit() else "a_" + s


def _lean(phi, env):
    """the formula as a Lean term over the core's connectives; env: atom -> Lean term"""
    if isinstance(phi, str):
        if phi in ("T", "F", "Z"):
            return phi
        return env[phi]
    if phi[0] == "not":
        return f"(znot {_lean(phi[1], env)})"
    return f"({_OP[phi[0]]} {_lean(phi[1], env)} {_lean(phi[2], env)})"


def _occ_env(phi, dirty):
    """per-occurrence variables: each occurrence of a dirty atom gets its own name"""
    count = {}
    names = []

    def walk(p):
        if isinstance(p, str):
            if p in dirty:
                count[p] = count.get(p, 0) + 1
                n = f"{_ident(p)}_{count[p]}"
                names.append(n)
                return f"(b2v {n})"
            return None
        return None

    # rebuild the term with per-occurrence leaves
    def term(p, fixed):
        if isinstance(p, str):
            if p in ("T", "F", "Z"):
                return p
            if p in dirty:
                return walk(p)
            return fixed[p]
        if p[0] == "not":
            return f"(znot {term(p[1], fixed)})"
        return f"({_OP[p[0]]} {term(p[1], fixed)} {term(p[2], fixed)})"
    return term, names


def emit_claim(name, formula, marking=None):
    """-> (lean text of one namespace with the statements, the judge's result)"""
    marking = dict(marking or {})
    r = ZJ.judge(formula, marking)
    phi = ZJ.formalize(formula)
    atoms = sorted(ZJ._atoms(phi))
    m = r["marking"]
    if any(v == "E" for v in m.values()):
        raise ValueError("a mark E (no subject) has no Lean value here — refused")
    dirty = [a for a in atoms if m.get(a, "Z") == "Z"]
    if len({_ident(a) for a in dirty}) != len(dirty):       # two binders of one name state something about ONE input
        raise ValueError("two inputs get the same Lean name: rename one")
    fixed = {a: m[a] for a in atoms if a not in dirty}
    v = r["verdict"]
    ns = "ZJ_" + re.sub(r"[^A-Za-z0-9_]", "_", name)
    out = [f"/- judge: {formula}   marking {marking or '{}'}", f"    -> {r['disposition']}, verdict {v}, grade "
           f"{r['grade']}, dirty {dirty} -/", f"namespace {ns}", "open V", "",
           "/-- a cleaned atom: true -> T, false -> F -/",
           "def b2v : Bool → V", "  | true => T", "  | false => F", ""]
    env_z = {a: ("Z" if a in dirty else fixed[a]) for a in atoms}
    out.append(f"theorem verdict : {_lean(phi, env_z)} = {v} := by decide")
    if dirty:
        if len(dirty) > CAP:
            raise ValueError(f"{len(dirty)} dirty atoms > cap {CAP}: refused")
        binders = " ".join(_ident(a) for a in dirty)
        env_b = {a: (f"(b2v {_ident(a)})" if a in dirty else fixed[a]) for a in atoms}
        body = _lean(phi, env_b)
        disp = r["disposition"]
        target = ZJ.side(disp)
        term, names = _occ_env(phi, set(dirty))
        tb = term(phi, fixed)
        if target:
            # EARNED / REFUTED, and the two CLASSICALLY verdicts: the claim holds in EVERY stable cleaning of the dirty atoms
            out.append(f"theorem stable : ∀ {binders} : Bool, {body} = {target} := by decide")
            if len(names) > len(dirty):
                if len(names) > CAP:
                    out.append(f"-- per-occurrence statement refused: {len(names)} occurrences > cap {CAP}")
                elif ZJ.classical_only(disp):
                    out.append(f"theorem not_outright : ¬ ∀ {' '.join(names)} : Bool, {tb} = {target} := by decide")
                else:
                    out.append(f"theorem outright : ∀ {' '.join(names)} : Bool, {tb} = {target} := by decide")
        else:
            # OPEN / ON CREDIT: the cleanings do not agree — both outcomes are reachable
            out.append(f"theorem reach_T : ∃ {binders} : Bool, {body} = T := by decide")
            out.append(f"theorem reach_F : ∃ {binders} : Bool, {body} = F := by decide")
    out += ["", f"end {ns}", ""]
    prints = [f"#print axioms {ns}.{t}" for t in ("b2v", "verdict", "stable", "reach_T", "reach_F", "outright",
                                                   "not_outright") if f"theorem {t} " in "\n".join(out) or t == "b2v"]
    return "\n".join(out) + "\n".join(prints) + "\n", r


def emit_detective(name, formula, marking, observed):
    """The answer of zdetective.py as Lean statements. observed: "world:T" | "world:F" | "judge:T" | "judge:F".
    -> (lean text of one namespace, zdetective's answer)"""
    import zdetective
    source, _, result = (x.strip() for x in observed.partition(":"))
    r = zdetective.detective(formula, marking, result, source)
    if "refused" in r:
        raise ValueError(f"zdetective gives no answer: {r['refused']}")
    phi = zdetective.as_judged(ZJ.formalize(formula), source, result)       # a bare input under judge:F is read as `a & a`
    atoms = sorted(ZJ._atoms(phi))
    dirty = [a for a in atoms if (marking or {}).get(a, "Z") == "Z"]
    fixed = {a: marking[a] for a in atoms if a not in dirty}
    idents = {a: _ident(a) for a in dirty}
    if len(set(idents.values())) != len(dirty):
        raise ValueError("two inputs get the same Lean name: rename one")
    world, cap = source == "world", DETECTIVE_CAP[source]
    leaf = (lambda n: f"(b2v {n})") if world else (lambda n: n)
    typ = "Bool" if world else "V"
    if len(dirty) > cap:
        raise ValueError(f"{len(dirty)} dirty inputs > cap {cap}: refused")
    val = {a: leaf(idents[a]) for a in dirty}
    body = _lean(phi, {**fixed, **val})
    came = f"{body} = {result}"
    every = f"∀ {' '.join(idents[a] for a in dirty)} : {typ}, " if dirty else ""
    some = f"∃ {' '.join(idents[a] for a in dirty)} : {typ}, " if dirty else ""
    out, names = [], []
    zdetective_caps = {"cap": zdetective.zreach.CAP, "max_work": zdetective.zreach.MAX_WORK}

    def say(t, statement, held=()):
        names.append(t)
        proof = "by decide"
        if not world and statement.startswith("∃"):
            # over the marks Lean is handed the filling itself and checks it: V has no decision procedure for ∃
            w = zdetective._filling(phi, {a: (marking or {}).get(a, "Z") for a in atoms}, result, "refinement", zdetective_caps, held)
            w = {**w, **dict(held)}
            proof = "⟨" + ", ".join(w[a] for a in dirty) + ", by decide⟩"
        out.append(f"theorem {t} : {statement} := {proof}")

    both = lambda d: " ∧ ".join(f"{val[a]} = {x}" for a, x in d.items())
    if r["outcome"] in ("CHANGED BETWEEN READS", "IMPOSSIBLE"):
        term, reads = _occ_env(phi, set(dirty))
        by_read = term(phi, fixed)
        of = {a: [n for n in reads if re.fullmatch(re.escape(idents[a]) + r"_\d+", n)] for a in dirty}
        if world and len(reads) > cap:
            raise ValueError(f"{len(reads)} reads of dirty inputs > cap {cap}: refused")
        say("no_single_value" if r["outcome"] != "IMPOSSIBLE" else "impossible", f"{every}{body} ≠ {result}")
        ev, so = (f"∀ {' '.join(reads)} : Bool, ", f"∃ {' '.join(reads)} : Bool, ") if reads else ("", "")
        steady = lambda a: " ∧ ".join(f"{x} = {y}" for x, y in zip(of[a], of[a][1:]))
        if r["outcome"] == "IMPOSSIBLE":
            if world and len(reads) > len(dirty):
                say("impossible_read_by_read", f"{ev}{by_read} ≠ {result}")
        else:
            say("reads_give_it", f"{so}{by_read} = {result}")
            for n, x in r["reads"].items():
                a, i = n.rsplit("@", 1)
                if x["state"] == "pinned":
                    say(f"read_{i}_of_{idents[a]}", f"{ev}{by_read} = {result} → (b2v {idents[a]}_{i}) = {x['could_be'][0]}")
                else:
                    for y in x["could_be"]:
                        say(f"read_{i}_of_{idents[a]}_could_be_{y}", f"{so}{by_read} = {result} ∧ (b2v {idents[a]}_{i}) = {y}")
            for a, x in r["inputs"].items():                       # read once, so it did not change
                once = f"(b2v {of[a][0]})"
                if x["state"] == "pinned":
                    say(f"{idents[a]}_was_{x['could_be'][0]}", f"{ev}{by_read} = {result} → {once} = {x['could_be'][0]}")
                else:
                    for y in x["could_be"]:
                        say(f"{idents[a]}_could_be_{y}", f"{so}{by_read} = {result} ∧ {once} = {y}")
            for a in dirty:
                if len(of[a]) < 2:
                    continue
                if a in r["moved"]["surely"]:
                    say(f"{idents[a]}_moved", f"{ev}{by_read} = {result} → ¬({steady(a)})")
                else:
                    say(f"{idents[a]}_may_have_stayed", f"{so}{by_read} = {result} ∧ {steady(a)}")
                others = [steady(b) for b in dirty if b != a and len(of[b]) > 1]
                if a in r["moved"]["alone_explains"]:
                    say(f"{idents[a]}_alone_explains", f"{so}{' ∧ '.join([by_read + ' = ' + result] + others)}")
                else:
                    say(f"{idents[a]}_alone_does_not_explain", f"{ev}{by_read} = {result} → ¬({' ∧ '.join(others)})")
    else:
        say("possible", some + came)
        if r["outcome"] == "NO TRACE":
            say("no_trace", every + came)
        for a, x in r["inputs"].items():
            i = idents[a]
            if x["state"] == "pinned":
                say(f"{i}_was_{x['could_be'][0]}", f"{every}{came} → {val[a]} = {x['could_be'][0]}")
                continue
            for y in x["could_be"]:
                say(f"{i}_could_be_{y}", f"{some}{came} ∧ {val[a]} = {y}", [(a, y)])
            for y in ("T", "F") if world else ("T", "F", "Z"):
                if y not in x["could_be"]:
                    say(f"{i}_not_{y}", f"{every}{came} → {val[a]} ≠ {y}")
        for k, d in enumerate(r["links"] + ([r["excluded_example"]] if "excluded_example" in r else []), 1):
            say(f"tie_{k}", f"{every}{came} → ¬({both(d)})")
    ns = "ZD_" + re.sub(r"[^A-Za-z0-9_]", "_", name)
    head = [f"/- looking back: {formula}   marking {marking or '{}'}   observed {source}:{result}",
            f"    -> {r['outcome']}: {zdetective.read_as(r)} -/", f"namespace {ns}", "open V",
            "set_option synthInstance.maxSize 4096     -- a tie among ten inputs is a long condition",
            "set_option synthInstance.maxHeartbeats 0", "set_option maxRecDepth 20000", ""]
    if world:
        head += ["/-- a value in the world: true -> T, false -> F -/", "def b2v : Bool → V", "  | true => T", "  | false => F", ""]
    return "\n".join(head + out + ["", f"end {ns}", ""] + [f"#print axioms {ns}.{t}" for t in names]) + "\n", r


HEADER = """import ZTL
/-!
  GENERATED by zjudge2lean.py from the judge's verdicts — do not edit by hand; regenerate.
  Every statement restates what ztljudge.judge said; every proof is `decide` (Lean enumerates).
  {title}
-/

open V

"""


def emit_file(claims, title=""):
    """claims: [(name, formula, marking)], or with a fourth item, `observed` ("world:T" …), for what its known result says of the
    inputs -> (lean text, [the judge's results, or zdetective's answers])"""
    parts, results = [HEADER.replace("{title}", title)], []
    for name, formula, marking, *observed in claims:
        text, r = emit_detective(name, formula, marking, observed[0]) if observed else emit_claim(name, formula, marking)
        parts.append(text)
        results.append(r)
    return "\n".join(parts), results


def _parse_mark(s):
    out = {}
    for kv in filter(None, (s or "").split(",")):
        k, v = kv.split("=")
        out[k.strip()] = v.strip()
    return out


def main(argv):
    import argparse
    ap = argparse.ArgumentParser(prog="zjudge2lean")
    ap.add_argument("--name", required=True)
    ap.add_argument("--formula", required=True)
    ap.add_argument("--mark", default="")
    ap.add_argument("--observed", help="the claim's result, known from outside: world:T, world:F, judge:T or judge:F")
    ap.add_argument("--out")
    a = ap.parse_args(argv)
    stray = sorted(set(_parse_mark(a.mark)) - set(ZJ._atoms(ZJ.formalize(a.formula))))
    if stray:
        raise SystemExit(f"a mark on what the formula does not name: {stray}")
    claims = [(a.name, a.formula, _parse_mark(a.mark))]
    if a.observed:                        # the judge's verdict on the claim, and what the known result says of its inputs
        claims.append((a.name, a.formula, _parse_mark(a.mark), a.observed))
    text, _ = emit_file(claims, title=a.name)
    if a.out:
        open(a.out, "w").write(text)
    else:
        print(text)


if __name__ == "__main__":
    main(sys.argv[1:])
