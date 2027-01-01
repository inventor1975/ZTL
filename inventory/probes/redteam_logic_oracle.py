# -*- coding: utf-8 -*-
"""
redteam_logic_oracle — ZTL's logic core rebuilt from its DEFINITIONS (2026-09-27).

An independent oracle for the red team of the logic core. Nothing here imports
the code under test (ztl, zverify, ztljudge, fixedpoint, zpassport); every
notion is written again from the words that define it:

  tables     SPEC.md "The principle": op(..Z..) = AND over the classical
             substitutions {T, F} of each Z argument; T iff T is forced under
             EVERY reading. Classical kernels written here, not imported.
  ev         a formula's value: an atom reads its marking (constants T/F/Z are
             their own value), a compound applies its connective to the values
             of its children (occurrences independent; greedy collapse).
  grades     zverify's docstring: HEREDITARY — the verdict is unchanged under
             every partial refinement (each mark left a mark or verified to T
             or F; Lean `refines`); SOUND — every completion gives one
             classical answer equal to the verdict; else until-verification.
  judge      ztljudge.judge's docstring: EARNED = T & hereditary; REFUTED =
             F & hereditary; ON CREDIT = T & not hereditary; E = nothing
             unverified, and an absent subject; OPEN otherwise.
  lazy       strong Kleene (fixedpoint.py's docstring: "Z flows").
  passport   zpassport's docstring: per strongly connected component of the
             dependency graph, from the lazy least fixed point: GROUNDED /
             DOWNSTREAM / INPUT / PARADOX (0 classical models) / INTRINSIC
             (1) / UNDERDETERMINED (>= 2), and the greedy oscillation period.

Formulas are the kernel's AST: an atom is a str, constants "T"/"F"/"Z", and
("not", a) / (op, a, b) with op in and, or, imp, xor, xnor.
"""
from itertools import product

T, F, Z = "T", "F", "Z"
VALS = (T, F, Z)
CONSTS = (T, F, Z)

# classical kernels, as truth functions on booleans
KERN1 = {"not": lambda a: not a}
KERN2 = {"and": lambda a, b: a and b,
         "or": lambda a, b: a or b,
         "imp": lambda a, b: (not a) or b,
         "xor": lambda a, b: a != b,
         "xnor": lambda a, b: a == b}
N = "N"   # the solver's phase: not forced / own sentence not yet determined (pure branch, 2026-11-22)
READ = {T: (True,), F: (False,), Z: (True, False), N: (True, False)}   # the classical readings


def lift1(op, x):
    return T if all(KERN1[op](a) for a in READ[x]) else F


def lift2(op, x, y):
    return T if all(KERN2[op](a, b) for a in READ[x] for b in READ[y]) else F


TABLE1 = {x: lift1("not", x) for x in VALS}
TABLE2 = {op: {(x, y): lift2(op, x, y) for x in VALS for y in VALS} for op in KERN2}


def ev(phi, env):
    """The greedy (ZTL) value. Iterative, so deep chains are fine."""
    stack, out = [(phi, 0)], []
    while stack:
        node, state = stack.pop()
        if isinstance(node, str):
            out.append(node if node in CONSTS else env[node])
        elif state == 0:
            stack.append((node, 1))
            for c in reversed(node[1:]):
                stack.append((c, 0))
        elif node[0] == "not":
            out.append(TABLE1[out.pop()])
        else:
            b = out.pop()
            a = out.pop()
            out.append(TABLE2[node[0]][(a, b)])
    return out[0]


def classical(phi, env):
    """Plain two-valued evaluation on a T/F environment (constants T/F only)."""
    if isinstance(phi, str):
        v = phi if phi in (T, F) else env[phi]
        return v == T
    if phi[0] == "not":
        return not classical(phi[1], env)
    return KERN2[phi[0]](classical(phi[1], env), classical(phi[2], env))


def atoms(phi):
    acc, stack = set(), [phi]
    while stack:
        n = stack.pop()
        if isinstance(n, str):
            if n not in CONSTS:
                acc.add(n)
        else:
            stack.extend(n[1:])
    return acc


# ------------------------------------------------------------------ grades
def refinements(marking):
    """Lean `refines v w`: w agrees with v wherever v is not the mark; where
    v is the mark, w is anything (mark, T or F). `marking` values: T/F/Z."""
    marks = sorted(a for a, v in marking.items() if v == Z)
    for combo in product(VALS, repeat=len(marks)):
        w = dict(marking)
        w.update(zip(marks, combo))
        yield w


def completions(marking):
    marks = sorted(a for a, v in marking.items() if v == Z)
    for combo in product((T, F), repeat=len(marks)):
        w = dict(marking)
        w.update(zip(marks, combo))
        yield w


def hereditary(phi, marking):
    v = ev(phi, marking)
    return all(ev(phi, w) == v for w in refinements(marking))


def sound(phi, marking):
    v = ev(phi, marking)
    return all(ev(phi, w) == v for w in completions(marking))


def grade(phi, marking):
    """marking: T/F/Z per atom of phi (Z = the mark)."""
    if hereditary(phi, marking):
        return "hereditary"
    return "sound" if sound(phi, marking) else "until-verification"


def reads(phi, env):
    """The classical values of phi over every reading of every OCCURRENCE (each occurrence of a Z atom read on its
    own), by brute force over sets — written without the Kleene tables, so that it checks them."""
    if isinstance(phi, str):
        x = phi if phi in CONSTS else env[phi]
        return {1} if x == T else {0} if x == F else {0, 1}
    if phi[0] == "not":
        return {1 - a for a in reads(phi[1], env)}
    return {KERN2[phi[0]](a, b) for a in reads(phi[1], env) for b in reads(phi[2], env)}


def occurrences(phi, acc=None):
    acc = {} if acc is None else acc
    if isinstance(phi, str):
        if phi not in CONSTS:
            acc[phi] = acc.get(phi, 0) + 1
    else:
        for s in phi[1:]:
            occurrences(s, acc)
    return acc


def stable(phi, marking):
    """The classical values of phi under the STABLE reading, by brute force: every completion of the Z atoms (each
    read the same at all its occurrences), and within it every read of each occurrence of a constant Z — a constant
    is not an atom, nothing completes it, so its occurrences stay free reads."""
    return set().union(*(reads(phi, w) for w in completions(marking)))


def disposition(verdict, grade_, unverified, absent, every_read, stable_):
    """ztljudge.judge's docstring, read literally (CLASSICALLY TRUE by completions since 2026-10-29, evening).
    `every_read`: the set `reads` gives; `stable_`: the set `stable` gives."""
    if every_read == {1}:
        return "EARNED"
    if every_read == {0}:
        return "REFUTED"
    if stable_ == {1}:
        return "UNEARNED, CLASSICALLY TRUE"
    if stable_ == {0}:
        return "UNEARNED, CLASSICALLY FALSE"
    if verdict == T:
        return "ON CREDIT"
    if absent and not unverified:
        return "E"
    return "OPEN"


# ------------------------------------------------------------------ forced (independent of zread)
def k2(op, a, b):
    """The forced outcome of a connective: the classical value if every reading of the parts gives the same
    one, else N (not forced). Re-derived here from READ, independently of the judge's code."""
    outs = {KERN2[op](x, y) for x in READ[a] for y in READ[b]}
    return (T if outs.pop() else F) if len(outs) == 1 else N


def k1l(x):
    outs = {KERN1["not"](a) for a in READ[x]}
    return (T if outs.pop() else F) if len(outs) == 1 else N


def ev_forced(phi, env):
    if isinstance(phi, str):
        x = phi if phi in CONSTS else env[phi]
        return x if x in (T, F) else N         # an open atom (the mark Z, or E) is not forced either way
    if phi[0] == "not":
        return k1l(ev_forced(phi[1], env))
    return k2(phi[0], ev_forced(phi[1], env), ev_forced(phi[2], env))


# ------------------------------------------------------------------ passports
def deps(phi):
    return atoms(phi)


def _cl_set(phi, b):
    """classical values of phi with every atom fixed by b and every CONSTANT Z read freely at each occurrence"""
    if isinstance(phi, str):
        if phi in CONSTS:
            return {True} if phi == T else {False} if phi == F else {True, False}
        return {b[phi]}
    if phi[0] == "not":
        return {not x for x in _cl_set(phi[1], b)}
    A, B = _cl_set(phi[1], b), _cl_set(phi[2], b)
    return {KERN2[phi[0]](x, y) for x in A for y in B}


def lfp_stable(system):
    """The stable grounding, re-implemented independently: an own sentence is determined when its definition
    is classically the same under every value of every open atom (own at N, input at Z); inputs stay Z."""
    v = {s: (Z if d == Z else N) for s, d in system.items()}
    while True:
        w = {}
        for s, d in system.items():
            if d == Z:
                w[s] = Z
                continue
            opn = sorted(a for a in atoms(d) if v.get(a, Z) in (Z, N))
            outs = set()
            for bits in product((True, False), repeat=len(opn)):
                outs |= _cl_set(d, {**{a: (x == T) for a, x in v.items() if x in (T, F)}, **dict(zip(opn, bits))})
            w[s] = (T if outs == {True} else F if outs == {False} else N)
        if w == v:
            return v
        v = w


def components(system):
    """SCCs by mutual reachability (quadratic, fine for small systems)."""
    names = sorted(system)
    reach = {s: set() for s in names}
    for s in names:
        todo = [d for d in deps(system[s]) if d in system]
        while todo:
            x = todo.pop()
            if x not in reach[s]:
                reach[s].add(x)
                todo.extend(d for d in deps(system[x]) if d in system)
    comps, seen = [], set()
    for s in names:
        if s in seen:
            continue
        c = sorted({s} | {t for t in reach[s] if s in reach[t]})
        seen |= set(c)
        comps.append(c)
    # dependencies first: a component after every component it reads
    order, placed = [], set()
    while len(order) < len(comps):
        for c in comps:
            if tuple(c) in placed:
                continue
            below = set()
            for s in c:
                below |= reach[s] - set(c)
            if all(any(b in d for d in order) for b in below):
                order.append(c)
                placed.add(tuple(c))
    return order


def greedy_period(comp, system, env, steps=64):
    v = {s: Z for s in comp}
    trace = [v]
    for _ in range(steps):
        v = {s: ev(system[s], {**env, **v}) for s in comp}
        if v in trace:
            return len(trace) - trace.index(v)
        trace.append(v)
    return None


def own_paradox(comp, system, lfp):
    """("PARADOX", period or None) if what stands above `comp` can be satisfied and never together with `comp`; else None."""
    above, todo = set(), list(comp)
    while todo:
        for n in deps(system[todo.pop()]) & set(system):
            if n not in above and n not in comp and lfp[n] not in (T, F):
                above.add(n)
                todo.append(n)
    free = [0]

    def freed(f):
        if f == Z:
            free[0] += 1
            return f"free{free[0]}"
        return f if isinstance(f, str) else (f[0],) + tuple(freed(x) for x in f[1:])
    ups, defs = sorted(above), {n: freed(system[n]) for n in sorted(above) + sorted(comp)}
    base = {n: v for n, v in lfp.items() if v in (T, F)}
    loose = [f"free{i + 1}" for i in range(free[0])]
    seen, alive = set(), False
    for combo in product((T, F), repeat=len(ups) + len(loose)):
        w = {**base, **dict(zip(ups + loose, combo))}
        if any(ev(defs[n], w) != w[n] for n in ups):
            continue
        seen.add(tuple(w[n] for n in ups))
        for c in product((T, F), repeat=len(comp)):
            full = {**w, **dict(zip(comp, c))}
            if all(ev(defs[s], full) == full[s] for s in comp):
                alive = True
    if not seen or alive:
        return None
    env_names = {n for s in comp for n in deps(system[s]) & set(system)} - set(comp)
    periods = {greedy_period(comp, system, {n: ({**base, **dict(zip(ups, u))})[n] for n in env_names}) for u in seen}
    return "PARADOX", (periods.pop() if len(periods) == 1 else None)


def passports(system):
    """name -> (kind, detail) with detail = period / model count / permanence."""
    lfp = lfp_stable(system)
    kind = {}
    for comp in components(system):
        cs = set(comp)
        if all(lfp[s] in (T, F) for s in comp):
            for s in comp:
                kind[s] = ("GROUNDED", None)
            continue
        env_names = set()
        for s in comp:
            env_names |= (deps(system[s]) & set(system)) - cs
        env = {n: lfp[n] for n in env_names}
        culprits = sorted(n for n in env_names if lfp[n] in (Z, N))
        if culprits:
            perm = any(kind[c][0] == "PARADOX" or kind[c] == ("DOWNSTREAM", "permanent")
                       for c in culprits)
            k = ("DOWNSTREAM", "permanent" if perm else "conditional")
            if not perm:
                # a loop of its own under open parents (zpassport's docstring, 2027-01-01): the WHOLE table above it and it,
                # every literal Z a free value, every classical assignment
                k = own_paradox(comp, system, lfp) or k
        elif len(comp) == 1 and not (deps(system[comp[0]]) & cs):
            k = ("INPUT", None)
        else:
            models = 0
            for combo in product((T, F), repeat=len(comp)):
                vc = dict(zip(comp, combo))
                if all(ev(system[s], {**env, **vc}) == vc[s] for s in comp):
                    models += 1
            p = greedy_period(comp, system, env)
            k = (("PARADOX", p) if models == 0 else ("INTRINSIC", 1) if models == 1
                 else ("UNDERDETERMINED", models))
        for s in comp:
            kind[s] = k
    return lfp, kind


# ------------------------------------------------------------------ generation
OPS = ["and", "or", "imp", "xor", "xnor"]


def random_formula(rnd, depth, atoms_, p_const=0.08):
    if depth == 0 or rnd.random() < 0.18:
        return rnd.choice(CONSTS) if rnd.random() < p_const else rnd.choice(atoms_)
    if rnd.random() < 0.2:
        return ("not", random_formula(rnd, depth - 1, atoms_, p_const))
    return (rnd.choice(OPS), random_formula(rnd, depth - 1, atoms_, p_const),
            random_formula(rnd, depth - 1, atoms_, p_const))


def all_formulas(size, leaves):
    """Every formula with exactly `size` nodes over the given leaves."""
    if size == 1:
        yield from leaves
        return
    for f in all_formulas(size - 1, leaves):
        yield ("not", f)
    for k in range(1, size - 1):
        for a in list(all_formulas(k, leaves)):
            for b in list(all_formulas(size - 1 - k, leaves)):
                for op in OPS:
                    yield (op, a, b)


SYM = {"and": "&", "or": "|", "imp": "->", "xor": "^", "xnor": "="}


def text_full(phi):
    """Fully parenthesised text for ztljudge.formalize."""
    if isinstance(phi, str):
        return phi
    if phi[0] == "not":
        return "~" + text_full(phi[1])
    return f"({text_full(phi[1])} {SYM[phi[0]]} {text_full(phi[2])})"
