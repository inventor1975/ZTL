# -*- coding: utf-8 -*-
"""
Expedition E18: the quarantine passport — kinds of ungroundedness.

Z was blind: the liar and the truth-teller both landed in quarantine
with the same mark. The passport cures the blindness WITHOUT touching
the logic: verdicts stay T/F, the tables and greediness are intact —
the passport is solver-side metadata about the quarantine set, computed
per strongly connected component of the dependency graph:

  GROUNDED         the stable lfp gives a classical value — no passport needed.
  PARADOX          the component has NO classical model (odd cycles),
                   whatever the open sentences above it turn out to be: the
                   refusal is PERMANENT — no act can ever lift it; the
                   greedy oscillation period is recorded (liar 2, carousel 4).
  INTRINSIC        exactly ONE classical model exists (Kripke's intrinsic
                   value): ungrounded, yet uniquely consistent — the
                   stipulation is FORCED, not chosen.
  UNDERDETERMINED  classical models exist (≥ 2): the refusal stands
                   UNTIL STIPULATION — an external choice grounds it.
  INPUT            a plain dirty input imported into the system:
                   the refusal stands until verification (E12).
  DOWNSTREAM       inherited quarantine: the component reads open
                   sentences (the culprits are listed - the provenance of
                   refusal, E7 again), or has an unnamed Z in it. Its refusal
                   is conditional if for SOME way of acting it is settled,
                   permanent if for none; and the culprit values under which
                   it is a paradox are named, if there are any.

WHAT "NO ACT CAN LIFT IT" MEANS (2027-01-01, and it is computed, `endings`). An act cleans a dirty input (a literal Z too), or
stipulates a loop, or a part of it, by values its definitions agree with whatever the rest turns out to be. What no act settles stays down, and the rest goes on.
So the kind is
given SENTENCE BY SENTENCE: PERMANENT is said of a sentence that no way of acting settles. Two earlier readings were wrong, both found
by reading against the grain. Theorems: lean/ZSettle.lean (`liar_never`, `beside_the_liar`, `largest`, the parity law `odd_ring_has_none`). Until that morning every component with an open culprit was "fine in itself": false for L ≡ ¬(L ∧ (u ∨ ¬u)),
a liar whatever u is. The first repair then asked for a JOINT model of everything above, and called permanent what one check settles:
a ≡ b ∨ u beside b ≡ a → ¬b (let u be T), x ≡ L ∨ u under the liar L. An adversarial reader found both the same afternoon.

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

from functools import lru_cache
from itertools import product

from ztl import T, F, Z, VALUES
from fixedpoint import EAGER, N, jump, ev_reg, least_fp_stable, stable_eval, fmt_v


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
def _cut(comp, system):
    """Sentences of `comp` whose values fix all the others: what is left without them has no loop. -> (the cut, the rest in order)"""
    reads = {s: deps(system[s]) & set(comp) for s in comp}

    def ordered(without):
        """the other sentences, each after what it reads; None if a loop is left"""
        left, order = {s: reads[s] - without for s in comp if s not in without}, []
        while left:
            free = sorted(s for s in left if not left[s] & left.keys())
            if not free:
                return None
            order += free
            for s in free:
                del left[s]
        return order
    best = None
    for start in (sorted(comp)[0], sorted(comp)[-1]):                    # neighbours first: a cut across a ring is a few in a row
        cut, todo = [], [start]
        while ordered(set(cut)) is None:
            x = todo.pop(0) if todo else next(s for s in sorted(comp) if s not in cut)
            if x in cut:
                continue
            cut.append(x)
            todo += sorted(reads[x] - set(cut) - set(todo))
        for x in list(cut):                                              # and nothing in it that is not needed
            if ordered(set(cut) - {x}) is not None:
                cut.remove(x)
        if best is None or len(cut) < len(best):
            best = cut
    return best, ordered(set(best))


LOOP_CAP = 12           # sentences guessed to walk one loop: 2^12 tries (a loop of 20 in a ring needs 1)


def component_models(comp, system, env):
    """Classical assignments to comp that are fixed points of its jump
    given the (classical) environment env. Only a cut of the loop is guessed, the rest is computed from it (2027-01-01: a loop of 20
    took 10 s, every assignment tried). None past LOOP_CAP."""
    cut, order = _cut(comp, system)
    if len(cut) > LOOP_CAP:
        return None
    models = []
    for combo in product((T, F), repeat=len(cut)):
        full = {**env, **dict(zip(cut, combo))}
        for s in order:
            full[s] = ev_reg(system[s], full, EAGER)
        if all(full[s] in (T, F) for s in comp) and all(ev_reg(system[s], full, EAGER) == full[s] for s in cut):
            models.append({s: full[s] for s in comp})
    return sorted(models, key=lambda m: [m[s] == F for s in comp])


WORLDS_WORK = 15_000    # definitions evaluated for ONE component while every way its inputs can turn out is walked; past it the
                        # component is not examined, and its report says so. MEASURED 2027-01-01: about 7 microseconds each
WORLDS_ALL = 45_000     # and in one whole system (components that need little go first, so a big one takes nothing from a small one)
DOWN = "down"           # a sentence no act settles in this world; its readers see an open value


class _Past(Exception):
    pass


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


def _put(f, values):
    return values.get(f, f) if isinstance(f, str) else (f[0],) + tuple(_put(x, values) for x in f[1:])


def remainder(system, lfp):
    """The sentences the fixed point left open, with the settled ones written in as constants: a settled sentence is no part of a
    loop, and what only it reads is nobody's culprit."""
    done = {n: v for n, v in lfp.items() if v in (T, F)}
    return {s: _put(d, done) for s, d in system.items() if s not in done}


def closure(comp, system):
    need, todo = set(comp), list(comp)
    while todo:
        for n in deps(system[todo.pop()]):
            if n not in need:
                need.add(n)
                todo.append(n)
    return sorted(need)


def endings(defs, left):
    """EVERY WAY THE ACTS CAN END in a system whose inputs are all clean: a loop is settled by any of its models, and a loop that has
    none stays down while the rest goes on. -> [{name: T | F | DOWN}]. left: [steps that may still be made]"""
    out, todo = [], [({s: d for s, d in defs.items() if d in (T, F)}, {s: d for s, d in defs.items() if d not in (T, F)})]
    while todo:
        v, open_ = todo.pop()                               # v: what is settled or down; open_: the definitions still without a value
        moved = True
        while moved and open_:                              # the stable fixed point, only over what is still open
            moved = False
            now = {**{s: Z for s in open_}, **{s: (Z if x == DOWN else x) for s, x in v.items()}}
            left[0] -= len(open_)
            if left[0] < 0:
                raise _Past
            for s in list(open_):
                x = stable_eval(open_[s], now, None)
                if x in (T, F):
                    v = {**v, s: x}
                    open_ = {k: d for k, d in open_.items() if k != s}
                    now[s] = x
                    moved = True
        if not open_:
            out.append(v)
            continue
        open_ = {s: _put(d, {n: x for n, x in v.items() if x != DOWN}) for s, d in open_.items()}
        c = sccs(open_)[0]                                  # dependencies first: it reads itself and what is down, no more
        for part in _settlements(c, open_, left):
            todo.append(({**v, **{s: part.get(s, DOWN) for s in c}}, {s: d for s, d in open_.items() if s not in c}))
    return out


def _parity(f):
    """is f a chain of denials and (non-)equivalences in which every sentence stands once? Then its value turns on each of them"""
    names = []

    def walk(g):
        if isinstance(g, str):
            if g not in VALUES:
                names.append(g)
            return g != Z
        return g[0] in ("not", "xor", "xnor") and all(walk(x) for x in g[1:])
    return walk(f) and len(names) == len(set(names))


def _settlements(c, defs, left):
    """The ways a component can be stipulated so that every definition agrees, whatever the sentences that are down may be: the largest
    ones, which may leave a part of it down; [{}] if nothing can be. For every assignment of the whole component the largest part of it that
    agrees is found by dropping what does not, until nothing is dropped. Exact, or _Past when the budget is not enough: then the
    component is reported as not examined, never as settled or lost."""
    if not any(set(c) & deps(defs[s]) for s in c):
        return [{}]
    below = sorted({n for s in c for n in deps(defs[s])} - set(c))

    def pay(n):
        left[0] -= n
        if left[0] < 0:
            raise _Past
    if not below:
        cut, _ = _cut(c, defs)
        if all(_parity(defs[s]) for s in c) and len(cut) <= LOOP_CAP:       # no part without the whole: each one turns on what it reads
            pay(len(c) << len(cut))
            return component_models(c, defs, {}) or [{}]
    if len(c) > LOOP_CAP:
        raise _Past
    parts = set()
    for v in product((T, F), repeat=len(c)):
        m, moved = dict(zip(c, v)), True
        while m and moved:
            pay(len(m))
            now = {**{n: Z for n in below}, **{s: m.get(s, Z) for s in c}}
            agree = {s: x for s, x in m.items() if stable_eval(defs[s], now, None) == x}
            m, moved = agree, len(agree) < len(m)
        if m:
            parts.add(tuple(sorted(m.items())))
    parts = [dict(p) for p in parts]
    return sorted((m for m in parts if not any(m.items() < o.items() for o in parts)), key=lambda m: sorted(m.items()), reverse=True) or [{}]


def fate(comp, system):
    """What can become of `comp`, whatever acts are made above it and in it (system: a `remainder`). -> {"settles": the sentences some
    way of acting settles, "dead": [culprit values under which not all of comp can be settled], "alive": is there a way that
    settles all of it} | None, not examined"""
    defs, free = named(system, closure(comp, system))
    for s in [s for s in defs if isinstance(defs[s], str) and defs[s] in free and s not in comp]:      # a plain dirty input is its own name
        free = [s if f == defs[s] else f for f in free]
        del defs[s]
    left = [WORLDS_WORK]
    reads = sorted({n for s in comp for n in deps(system[s])} - set(comp))
    settles, seen, good = set(), set(), set()
    try:
        if 1 << len(free) > WORLDS_WORK:
            raise _Past
        for bits in product((T, F), repeat=len(free)):
            world = dict(zip(free, bits))
            for e in endings({**defs, **world}, left):
                settles |= {s for s in comp if e[s] != DOWN}
                key = tuple((c, e[c]) for c in reads)
                seen.add(key)
                if all(e[s] != DOWN for s in comp):
                    good.add(key)
    except _Past:
        return None
    dead = sorted((k for k in seen - good if all(v != DOWN for _, v in k)), key=lambda k: [v == F for _, v in k])
    return {"settles": settles, "dead": [dict(k) for k in dead], "alive": bool(good), "steps": WORLDS_WORK - left[0],
            "ways": [dict(k) for k in seen if all(v != DOWN for _, v in k)]}


def own_period(comp, system, ways):
    """the greedy period of a component, if it is the same for all `ways` its culprits can turn out (and its literal Zs); else None"""
    defs, zs = named(system, comp)
    if len(ways) << len(zs) > 64:
        return None
    periods = {oscillation_period(comp, defs, {**w, **dict(zip(zs, v))}) for w in ways for v in product((T, F), repeat=len(zs))}
    return periods.pop() if len(periods) == 1 else None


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
    """`_passports`, each system worked out once: one document asks for the same one several times."""
    lfp, reports, kinds = _once(tuple(sorted(system.items(), key=lambda kv: kv[0])))
    return dict(lfp), list(reports), dict(kinds)


@lru_cache(maxsize=32)
def _once(items):
    return _passports(dict(items))


def _passports(system):
    """Passport per component.

    Returns THREE things, not two: `(lfp, reports, comp_kind)` — the least
    fixed point, a report per component as `(members, kind, why)`, and the
    kind-with-model-count per name. The docstring said two until 2026-08-19,
    which cost a caller two unpacking errors before anyone read the code."""
    lfp = least_fp_stable(system)
    comp_kind = {s: ("GROUNDED", None) for s in system if lfp[s] in (T, F)}
    reports = []
    rest = remainder(system, lfp)
    comps = sccs(rest)
    fates, spent = {}, 0
    for comp in sorted(comps, key=lambda c: len(closure(c, rest))):      # the small ones first, whatever their names
        if spent <= WORLDS_ALL and (deps_out(comp, rest) or _has_z(comp, rest)) and not _plain(comp, rest):
            fates[tuple(comp)] = f = fate(comp, rest)
            spent += f["steps"] if f else WORLDS_WORK
    for comp in comps:
        culprits = deps_out(comp, rest)
        if _plain(comp, rest):
            kind = {comp[0]: ("INPUT", None)}
            reports.append((comp, "INPUT", "dirty input; refusal until verification"))
        elif culprits or _has_z(comp, rest):
            kind, report = _under(comp, rest, culprits, fates.get(tuple(comp)), comp_kind)
            reports.append(report)
        else:
            kind, report = _closed(comp, rest)
            reports.append(report)
        comp_kind.update(kind)
    return lfp, reports, comp_kind


def deps_out(comp, system):
    return sorted({n for s in comp for n in deps(system[s])} - set(comp))


def _has_z(comp, system):
    return any(_literal_z(system[s]) for s in comp)


def _literal_z(f):
    return f == Z if isinstance(f, str) else any(_literal_z(x) for x in f[1:])


def _plain(comp, system):
    """a dirty input: one sentence that reads none (its definition is a Z, or made of Zs)"""
    return len(comp) == 1 and not deps(system[comp[0]])


def _under(comp, system, culprits, f, comp_kind):
    """a component under open sentences (or with a literal Z in it) -> (kind by name, report)"""
    over = f"{culprits}" if culprits else "the unnamed Z in it"
    broken_above = any(comp_kind[c][0] == "PARADOX" or comp_kind[c] == ("DOWNSTREAM", "permanent") for c in culprits)
    if f is None:
        return ({s: ("DOWNSTREAM", "conditional") for s in comp}, (comp, "DOWNSTREAM",
                f"culprits {over}, refusal conditional; whether it is a paradox of its own was not examined"))
    lost = [s for s in comp if s not in f["settles"]]
    saved = [s for s in comp if s in f["settles"]]
    if lost and not broken_above and not any(set(comp) & deps(system[s]) for s in comp):       # no loop: not its own doing
        return {s: ("DOWNSTREAM", "permanent") for s in comp}, (comp, "DOWNSTREAM",
                f"culprits {over}, refusal permanent: each of them can be settled, but never so that this is")
    if lost and not broken_above:
        p = own_period(comp, system, f["ways"])
        kind = {s: ("PARADOX", p) if s in lost else ("DOWNSTREAM", "conditional") for s in comp}
        return kind, (comp, "PARADOX", f"no classical models whatever {over} turn out to be" + (f"; oscillation period {p}" if p else "")
                      + "; refusal PERMANENT" + (f" for {lost}; {saved} can still be settled" if saved else ""))
    kind = {s: ("DOWNSTREAM", "permanent" if s in lost else "conditional") for s in comp}
    say = f"culprits {over}, refusal {'permanent' if lost else 'conditional'}"
    if lost and saved:
        say += f" for {lost}; {saved} can still be settled"
    if not lost and not f["alive"]:
        say += "; each of them can be settled, never all together"
    dead = f["dead"]
    if dead and not lost:
        say += "; a PARADOX where " + " or ".join(", ".join(f"{k}={v}" for k, v in d.items()) or "the Z is cleaned the wrong way" for d in dead[:4])
        say += f" (and {len(dead) - 4} more)" if len(dead) > 4 else ""
    return kind, (comp, "DOWNSTREAM", say)


def _closed(comp, system):
    """a loop that reads nothing but itself -> (kind by name, report)"""
    models = component_models(comp, system, {})
    # THE PERIOD IS REPORTED FOR EVERY CYCLIC COMPONENT, not only for PARADOX. It used to be printed only where the model count was
    # zero, and that hid a real distinction: the truth-teller τ ≡ τ and the even cycle A ≡ ¬B, B ≡ ¬A both report "2 classical
    # models; refusal until stipulation" — the SAME passport, byte for byte — while their greedy periods are 1 and 2. `zparadox`
    # had measured that difference since it was written; the passport simply did not carry it. Model count answers "how many ways
    # could this be settled", period "what does the machine do when it is not"; neither implies the other.
    p = oscillation_period(comp, system, {})
    if models is None:
        return ({s: ("DOWNSTREAM", "conditional") for s in comp}, (comp, "DOWNSTREAM",
                f"culprits [], refusal conditional; a loop too tangled to be walked: whether it has a classical model was not examined"))
    if len(models) == 1:
        forced = ", ".join(f"{k}={v}" for k, v in sorted(models[0].items()))
        return {s: ("INTRINSIC", 1) for s in comp}, (comp, "INTRINSIC", f"exactly one classical model ({forced}); oscillation period {p}; "
                                                     "the stipulation is FORCED, not chosen")
    if models:
        return {s: ("UNDERDETERMINED", len(models)) for s in comp}, (comp, "UNDERDETERMINED", f"{len(models)} classical models; "
                                                                     f"oscillation period {p}; refusal until stipulation")
    f = fate(comp, system)
    if f is None:                                   # no model of the whole: that is known; of a part, it is not: so nothing is called lost
        return ({s: ("DOWNSTREAM", "conditional") for s in comp}, (comp, "PARADOX", f"no classical models; oscillation period {p}; refusal "
                "PERMANENT for the loop as a whole; whether a part of it can be stipulated was not examined"))
    saved = sorted(f["settles"])
    lost = [s for s in comp if s not in saved]
    return ({s: ("PARADOX", p) if s in lost else ("DOWNSTREAM", "conditional") for s in comp},
            (comp, "PARADOX", f"no classical models; oscillation period {p}; refusal PERMANENT"
             + (f" for {lost}; {saved} can still be stipulated" if saved else "")))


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
    "I":  ("xnor", "I", "I"),                 # one model, T: grounded by its form
    "K":  ("or", "K", "M"), "M": ("not", "K"),  # intrinsic: one model, K = T and M = F, which no grounding reaches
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
