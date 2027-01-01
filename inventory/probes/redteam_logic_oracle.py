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


def _open_part(system, lfp):
    """what the fixed point left open, the settled names written in as constants, every literal Z under a free name"""
    free = []

    def walk(f):
        if isinstance(f, str):
            if f == Z:
                free.append(f"#{len(free)}")
                return free[-1]
            return lfp[f] if lfp.get(f) in (T, F) else f
        return (f[0],) + tuple(walk(x) for x in f[1:])
    return {s: walk(d) for s, d in system.items() if lfp[s] not in (T, F)}, free


def settleable(system, lfp):
    """Names some act settles (zpassport's docstring, 2027-01-01), said WITHOUT any walk: the unnamed inputs get T or F; then any
    assignment to SOME of the open sentences will do in which each of them has the value its definition gives whatever the others
    are. (Cleaning and stipulating is all an act can do, and both only ever lead to such an assignment.)"""
    defs, free = _open_part(system, lfp)
    names, out = sorted(defs), set()
    for v in product((T, F), repeat=len(free)):
        w = dict(zip(free, v))
        for p in product((T, F, None), repeat=len(names)):
            have = {n: x for n, x in zip(names, p) if x is not None}
            if set(have) <= out:
                continue
            rest = [n for n in names if n not in have]
            if all(ev(defs[n], {**w, **have, **dict(zip(rest, r))}) == x for r in product((T, F), repeat=len(rest)) for n, x in have.items()):
                out |= set(have)
    return out


def passports(system):
    """name -> (kind, detail) with detail = period / model count / permanence; the period only of a loop that reads nothing else."""
    lfp = lfp_stable(system)
    kind = {s: ("GROUNDED", None) for s in system if lfp[s] in (T, F)}
    defs, free = _open_part(system, lfp)
    can = settleable(system, lfp)
    for comp in components(defs):
        cs = set(comp)
        reads = set().union(*(deps(defs[s]) for s in comp))
        culprits, zs = reads & set(defs) - cs, reads & set(free)
        loop = bool(reads & cs)
        if len(comp) == 1 and not reads & set(defs):
            kind[comp[0]] = ("INPUT", None)
            continue
        if not culprits and not zs:
            models = sum(all(ev(defs[s], dict(zip(comp, v))) == x for s, x in zip(comp, v)) for v in product((T, F), repeat=len(comp)))
            if models:
                kind.update({s: ("INTRINSIC", 1) if models == 1 else ("UNDERDETERMINED", models) for s in comp})
                continue
        for s in comp:
            if s in can:
                kind[s] = ("DOWNSTREAM", "conditional")
            elif loop and culprits <= can:
                kind[s] = ("PARADOX", greedy_period(comp, defs, {}) if not culprits and not zs else None)
            else:
                kind[s] = ("DOWNSTREAM", "permanent")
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
