# -*- coding: utf-8 -*-
"""
Expedition E18: the quarantine passport — kinds of ungroundedness.

Z was blind: the liar and the truth-teller both landed in quarantine
with the same mark. The passport cures the blindness WITHOUT touching
the logic: verdicts stay T/F, the tables and greediness are intact —
the passport is solver-side metadata about the quarantine set, computed
per strongly connected component of the dependency graph:

  GROUNDED         the stable lfp gives a classical value — no passport needed.
  PARADOX          the component has NO classical model consistent with
                   its grounded environment (odd cycles): the refusal is
                   PERMANENT — no act can ever lift it; the greedy
                   oscillation period is recorded (liar 2, carousel 4).
  INTRINSIC        exactly ONE classical model exists (Kripke's intrinsic
                   value): ungrounded, yet uniquely consistent — the
                   stipulation is FORCED, not chosen.
  UNDERDETERMINED  classical models exist (≥ 2): the refusal stands
                   UNTIL STIPULATION — an external choice grounds it.
  INPUT            a plain dirty input imported into the system:
                   the refusal stands until verification (E12).
  DOWNSTREAM       inherited quarantine: the component reads open
                   sentences, and for SOME way they can turn out it has a
                   classical model; culprits are listed — the provenance of
                   refusal (E7 again), and so are their values under which
                   the component is a paradox, if there are any.
                   Until 2027-01-01 every component with an open culprit came
                   here, "the component itself is fine" — false for
                   L ≡ ¬(L ∧ (u ∨ ¬u)), a liar whatever u is: the refusal was
                   called conditional and the reader sent to check u. Found by
                   reading the docket backwards (zdetective.py). Such a component
                   is now PARADOX.

Operational meaning (the stipulation theorem — MEASURED here on the zoos; PROVED for every finite system in
lean/ZStipulate.lean, `V.stipulation`, zero axioms, 2026-11-27; tied by inventory/zpassport_lean_bridge.py):
UNDERDETERMINED ⟺ stipulating any of its classical models grounds the
component and disturbs nothing already grounded; PARADOX ⟺ every
stipulation contradicts the component's own definitions. The E12 pair
(value, warranty) extends to refusals: quarantine = (Z, passport).

Kripke's taxonomy (grounded/paradoxical/intrinsically ungrounded) and
the revision-theoretic oscillation signatures (Gupta–Belnap), here as
a computable instrument over finite systems.
"""

from itertools import product

from ztl import T, F, Z, VALUES
from fixedpoint import EAGER, N, jump, ev_reg, least_fp_stable, fmt_v


# ------------------------------------------------------ dependency graph
def deps(phi, acc=None):
    if acc is None:
        acc = set()
    if isinstance(phi, str):
        if phi not in VALUES:
            acc.add(phi)
    else:
        for part in phi[1:]:
            deps(part, acc)
    return acc


def sccs(system):
    """Tarjan (iterative). Emits components dependencies-first."""
    graph = {s: sorted(deps(d) & set(system)) for s, d in system.items()}
    index, low, on_stack = {}, {}, set()
    stack, out, counter = [], [], [0]

    def strongconnect(v0):
        work = [(v0, 0)]
        while work:
            v, i = work.pop()
            if i == 0:
                index[v] = low[v] = counter[0]
                counter[0] += 1
                stack.append(v)
                on_stack.add(v)
            recurse = False
            for j in range(i, len(graph[v])):
                w = graph[v][j]
                if w not in index:
                    work.append((v, j + 1))
                    work.append((w, 0))
                    recurse = True
                    break
                if w in on_stack:
                    low[v] = min(low[v], index[w])
            if recurse:
                continue
            if low[v] == index[v]:
                comp = []
                while True:
                    w = stack.pop()
                    on_stack.discard(w)
                    comp.append(w)
                    if w == v:
                        break
                out.append(sorted(comp))
            if work:
                parent = work[-1][0]
                low[parent] = min(low[parent], low[v])

    for v in sorted(system):
        if v not in index:
            strongconnect(v)
    return out


# ------------------------------------------------------------- passports
def component_models(comp, system, env):
    """Classical assignments to comp that are fixed points of its jump
    given the (classical) environment env."""
    models = []
    for combo in product((T, F), repeat=len(comp)):
        vc = dict(zip(comp, combo))
        full = {**env, **vc}
        if all(ev_reg(system[s], full, EAGER) == vc[s] for s in comp):
            models.append(vc)
    return models


WORLDS_WORK = 1 << 13   # assignments tried in ONE call of `passports` while walking the ways open sentences can turn out (its
                        # components share it); past it a component is not examined, and its report says so


def named(system, comp):
    """The definitions of `comp` with every LITERAL Z inside them given a name of its own, and those names. A literal Z is a dirty
    input nobody named: in `u ∨ Z` a cleaning may put T there. (A paradox "whatever turns out above" must hold for that too.)"""
    names = []

    def walk(f):
        if f == Z:
            names.append(f"{comp[0]}#Z{len(names)}")
            return names[-1]
        return f if isinstance(f, str) else (f[0],) + tuple(walk(x) for x in f[1:])
    return {s: walk(system[s]) for s in comp}, names


def models_cleaned(comp, system, env, spent):
    """The classical models of `comp` in the classical environment `env`, over every cleaning of its literal Zs."""
    defs, zs = named(system, comp)
    spent["left"] -= 1 << (len(comp) + len(zs))
    if spent["left"] < 0:
        return []
    out = []
    for v in product((T, F), repeat=len(zs)):
        for m in component_models(comp, defs, {**env, **dict(zip(zs, v))}):
            if m not in out:
                out.append(m)
    return out


def worlds_above(comp, system, lfp, comps, spent):
    """Every way the open sentences that `comp` rests on can turn out TOGETHER: an input T or F, a loop any of its classical
    models, a defined sentence its value there. The worlds are a list of {name: T | F}, None past WORLDS_WORK. Joint, not name by name:
    u and w ≡ ¬u are never both T. A paradox above has no world, so none is left."""
    need, todo = set(), sorted({n for s in comp for n in deps(system[s])} - set(comp))
    while todo:
        n = todo.pop()
        if n in need or lfp[n] in (T, F):
            continue
        need.add(n)
        todo += sorted(deps(system[n]))
    worlds, key = [{}], frozenset(need)
    if key in spent["worlds"]:
        return spent["worlds"][key]
    spent["worlds"][key] = None
    for c in comps:                                     # dependencies first
        c = sorted(need & set(c))                       # the open part: a loop may have sentences already settled
        if not c:
            continue
        reads = {n for s in c for n in deps(system[s])}
        out = []
        for w in worlds:
            env = {n: (lfp[n] if lfp[n] in (T, F) else w.get(n)) for n in reads - set(c)}
            out += [{**w, **m} for m in models_cleaned(c, system, env, spent)]      # a plain dirty input: T and F
            if spent["left"] < 0:
                return None
        worlds = out
    spent["worlds"][key] = worlds
    return worlds


def own_fate(comp, system, lfp, comps, culprits, spent):
    """Has the component a classical model in the worlds above it? -> ("never", period or None) | ("always", []) |
    ("sometimes", [culprit values under which it has none]) | ("not examined", [])."""
    worlds = worlds_above(comp, system, lfp, comps, spent)
    if not worlds:
        return "not examined", []
    reads = {n for s in comp for n in deps(system[s])} - set(comp)
    fate, periods = {}, set()
    for w in worlds:
        key = tuple((c, w[c]) for c in culprits)        # the component reads the open part of a world through its culprits
        if key not in fate:
            env = {n: (lfp[n] if lfp[n] in (T, F) else w[n]) for n in reads}
            fate[key] = bool(models_cleaned(comp, system, env, spent))
            if spent["left"] < 0:
                return "not examined", []
            if not fate[key]:
                periods.add(oscillation_period(comp, system, env))
    dead = [dict(k) for k, alive in fate.items() if not alive]
    if len(dead) == len(fate):
        return "never", (periods.pop() if len(periods) == 1 else None)
    return ("sometimes", dead) if dead else ("always", [])


def oscillation_period(comp, system, env, steps=32):
    v = {s: Z for s in comp}
    trace = [v]
    for _ in range(steps):
        v = {s: ev_reg(system[s], {**env, **v}, EAGER) for s in comp}
        if v in trace:
            return len(trace) - trace.index(v)
        trace.append(v)
    return None


def passports(system):
    """Passport per component.

    Returns THREE things, not two: `(lfp, reports, comp_kind)` — the least
    fixed point, a report per component as `(members, kind, why)`, and the
    kind-with-model-count per name. The docstring said two until 2026-08-19,
    which cost a caller two unpacking errors before anyone read the code."""
    lfp = least_fp_stable(system)
    comp_kind = {}
    reports = []
    comps, spent = sccs(system), {"left": WORLDS_WORK, "worlds": {}}
    for comp in comps:
        names = set(comp)
        if all(lfp[s] in (T, F) for s in comp):
            for s in comp:
                comp_kind[s] = ("GROUNDED", None)
            continue
        env_names = set()
        for s in comp:
            env_names |= deps(system[s]) - names
        env = {n: lfp[n] for n in env_names}
        if any(v in (Z, N) for v in env.values()):
            culprits = sorted({n for n in env_names if lfp[n] in (Z, N)})
            permanent = any(comp_kind[c][0] in ("PARADOX",)
                            or (comp_kind[c][0] == "DOWNSTREAM"
                                and comp_kind[c][1] == "permanent")
                            for c in culprits)
            fate, what = ("inherited", []) if permanent else own_fate(comp, system, lfp, comps, culprits, spent)
            if fate == "never":
                kind = ("PARADOX", what)
                reports.append((comp, "PARADOX",
                                f"no classical models whatever {culprits} turn out to be"
                                + (f"; oscillation period {what}" if what else "") + "; refusal PERMANENT"))
            else:
                kind = ("DOWNSTREAM", "permanent" if permanent else "conditional")
                reports.append((comp, kind[0],
                                f"culprits {culprits}, refusal {kind[1]}"
                                + ("; a PARADOX where " + " or ".join(
                                    ", ".join(f"{k}={v}" for k, v in d.items()) for d in what[:4])
                                   + (f" (and {len(what) - 4} more)" if len(what) > 4 else "") if what else "")
                                + ("; whether it is a paradox of its own was not examined" if fate == "not examined" else "")))
        else:
            self_ref = any(names & deps(system[s]) for s in comp)
            if not self_ref and len(comp) == 1:
                kind = ("INPUT", None)
                reports.append((comp, "INPUT",
                                "dirty input; refusal until verification"))
            else:
                models = component_models(comp, system, env)
                # THE PERIOD IS REPORTED FOR EVERY CYCLIC COMPONENT, not only
                # for PARADOX. It used to be printed only where the model count
                # was zero, and that hid a real distinction: the truth-teller
                # τ ≡ τ and the even cycle A ≡ ¬B, B ≡ ¬A both report "2
                # classical models; refusal until stipulation" — the SAME
                # passport, byte for byte — while their greedy periods are 1
                # and 2. `zparadox` had measured that difference since it was
                # written; the passport simply did not carry it, so two
                # components a reader must tell apart looked identical.
                # Model count answers "how many ways could this be settled".
                # Period answers "what does the machine do when it is not".
                # They are different questions and neither implies the other.
                p = oscillation_period(comp, system, env)
                if len(models) == 1:
                    kind = ("INTRINSIC", 1)
                    forced = ", ".join(f"{k}={v}" for k, v
                                       in sorted(models[0].items()))
                    reports.append((comp, "INTRINSIC",
                                    f"exactly one classical model "
                                    f"({forced}); oscillation period {p}; "
                                    f"the stipulation is FORCED, not chosen"))
                elif models:
                    kind = ("UNDERDETERMINED", len(models))
                    reports.append((comp, "UNDERDETERMINED",
                                    f"{len(models)} classical models; "
                                    f"oscillation period {p}; "
                                    f"refusal until stipulation"))
                else:
                    kind = ("PARADOX", p)
                    reports.append((comp, "PARADOX",
                                    f"no classical models; oscillation "
                                    f"period {p}; refusal PERMANENT"))
        for s in comp:
            comp_kind[s] = kind
    return lfp, reports, comp_kind


# ------------------------------------------------ the stipulation theorem
def stipulate(system, choice):
    """Replace the chosen sentences' definitions by constants."""
    return {s: (choice[s] if s in choice else d) for s, d in system.items()}


def stipulation_theorem(system):
    """UNDERDETERMINED components: every classical model, once stipulated,
    grounds the component and never disturbs the grounded part.
    PARADOX components: every stipulation contradicts a definition."""
    lfp, reports, _ = passports(system)
    grounded_before = {s: v for s, v in lfp.items() if v in (T, F)}
    ok_under = checked_under = 0
    ok_par = checked_par = 0
    for comp, kind, _ in reports:
        names = set(comp)
        env_names = set()
        for s in comp:
            env_names |= deps(system[s]) - names
        env = {n: lfp[n] for n in env_names}
        if kind in ("UNDERDETERMINED", "INTRINSIC"):
            for m in component_models(comp, system, env):
                checked_under += 1
                lfp2 = least_fp_stable(stipulate(system, m))
                if all(lfp2[s] == m[s] for s in comp) and \
                   all(lfp2[s] == v for s, v in grounded_before.items()):
                    ok_under += 1
        elif kind == "PARADOX":
            for combo in product((T, F), repeat=len(comp)):
                vc = dict(zip(comp, combo))
                checked_par += 1
                full = {**env, **vc}
                if any(ev_reg(system[s], full, EAGER) != vc[s]
                       for s in comp):
                    ok_par += 1     # the decree contradicts a definition
    return ok_under, checked_under, ok_par, checked_par


# ------------------------------------------------------------------ zoos
MIXED = {
    "λ":  ("not", "λ"),                       # liar — paradox, period 2
    "τ":  "τ",                                # truth-teller — 2 models
    "A":  "B", "B": ("not", "A"),             # carousel — paradox, period 4
    "E1": ("not", "E2"), "E2": ("not", "E1"),  # even cycle — 2 models
    "I":  ("xnor", "I", "I"),                 # intrinsic: unique model T
    "m":  "Z",                                # dirty input
    "g0": "T",                                # grounded
    "g1": ("not", "λ"),                       # downstream of the liar
    "g2": ("or", "E1", ("not", "E1")),        # downstream of a choice
    "g3": ("or", "g0", "g0"),                 # grounded via g0
}

RUSSELL = {}
for x in ("a", "b", "R"):
    RUSSELL[f"{x}∈a"] = "F"
    RUSSELL[f"{x}∈b"] = "T" if x == "b" else "F"
    RUSSELL[f"{x}∈R"] = ("not", f"{x}∈{x}")


def cycle_system(pattern):
    n = len(pattern)
    return {f"s{i}": (("not", f"s{(i + 1) % n}") if inv else f"s{(i + 1) % n}")
            for i, inv in enumerate(pattern)}


if __name__ == "__main__":
    print("=" * 72)
    print("E18. THE QUARANTINE PASSPORT: WHY REFUSED, AND IS IT LIFTABLE")
    print("=" * 72)

    print("\n### The mixed zoo: one system, every kind at once")
    lfp, reports, kinds = passports(MIXED)
    grounded = sorted(s for s, v in lfp.items() if v in (T, F))
    print(f"  grounded (no passport needed): {grounded}")
    for comp, kind, detail in reports:
        print(f"  {str(comp):14s} {kind:15s} {detail}")
    print("  Verdicts and tables untouched: the passport lives in the")
    print("  solver's report — the grounded part is exactly the E9-lfp.")

    print("\n### The stipulation theorem (operational meaning of the kinds)")
    ou, cu, op_, cp = stipulation_theorem(MIXED)
    print(f"  UNDERDETERMINED: stipulations grounding cleanly: {ou} of {cu}")
    print(f"  PARADOX: decrees contradicting their own definitions: "
          f"{op_} of {cp}")
    both = ou == cu and op_ == cp and cu > 0 and cp > 0
    print(f"  {'✓ STIPULATION THEOREM: total' if both else '✗ FAILED'} — "
          f"underdetermined ⟺ liftable by choice, paradox ⟺ permanent")

    print("\n### Parity cross-check (E2 through the passport)")
    good = bad = 0
    for n in range(1, 6):
        for pattern in product((0, 1), repeat=n):
            sysc = cycle_system(pattern)
            _, reps, _ = passports(sysc)
            kind = reps[0][1] if reps else "GROUNDED"
            expect = "PARADOX" if sum(pattern) % 2 else "UNDERDETERMINED"
            if reps and kind == expect:
                good += 1
            elif not reps and sum(pattern) % 2 == 0:
                good += 1    # fully grounded even cycle (no inversions...)
            else:
                bad += 1
                print(f"  ✗ n={n} pattern={pattern}: {kind}")
    print(f"  cycles 1–5, all patterns: parity cross-check: {good} of "
          f"{good + bad} ✓" if bad == 0 else f"  ✗ mismatches: {bad}")

    print("\n### Russell under the passport")
    lfpR, repsR, _ = passports(RUSSELL)
    for comp, kind, detail in repsR:
        print(f"  {str(comp):14s} {kind:15s} {detail}")
    print(f"  grounded facts: "
          f"{sorted(s for s, v in lfpR.items() if v in (T, F))}")
    lfpS, repsS, _ = passports({"S∈S": "S∈S"})
    for comp, kind, detail in repsS:
        print(f"  twin {str(comp):9s} {kind:15s} {detail}")

    print("\n### Honest caveats")
    print("  Yablo stays invisible: every finite truncation is grounded")
    print("  (E3) — the passport of infinite regress needs an infinite")
    print("  instrument; recorded as a limitation, not silently ignored.")
    print("  Refusal classes now mirror E12: INPUT — until verification;")
    print("  UNDERDETERMINED — until stipulation; PARADOX/DOWNSTREAM-of-")
    print("  paradox — permanent. Quarantine = (Z, passport).")
    if not both or bad:
        raise SystemExit("PASSPORT MEASUREMENT FAILED — stop.")
