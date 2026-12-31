# -*- coding: utf-8 -*-
"""zcdcl — OUR conflict-driven SAT solver, which writes its own refutation certificate (2026-11-30).

WHY (the curator, 2026-11-30: «а вот тут мы же свой писали? Может можно в нашем доделать… Не хочется сторонне
зависеть»). The judge's CLASSICALLY TRUE asks a classical question — is the claim T (F) in every completion of its dirty
atoms, i.e. has its negation (the claim) no model. `zreach` answers it exactly by the claim's TREE, so its cost grows
with the atoms that meet at one node, and past that it refuses. A conflict-driven search does not walk the tree: it
assigns, propagates, and on a conflict LEARNS a clause that forbids the combination, jumping back past the decisions
that did not matter. The form of the formula stops mattering; the hardness proved in E57 (`ZHeredTaut`) does not go
away — pigeonhole formulas stay exponential for this kind of search too.

ZERO TRUST TO THIS FILE (the rule of 2026-10-09: search outside, check in ZTL). A "yes" comes with a model, which the
caller re-evaluates with `ev`. A "no" comes with an LRAT certificate: every learned clause with the ids of the clauses
whose unit propagation refutes its negation, and finally the empty clause. `zlrat.check` (the Python twin of
lean/ZLrat.lean, whose `check_sound` is proved on the empty axiom list) accepts or rejects it, and so can the Lean
kernel (lrat/lrat2lean.py). A bug here can make the search fail or the certificate be rejected; it cannot make a
wrong "no" pass the checker.

WHAT IT IS. Two watched literals; first-UIP conflict analysis; activity-ordered decisions (bumped on conflicts,
decayed), saved phases; Luby restarts. No clause deletion, no minimisation of learned clauses (each would complicate
the certificate; neither changes what is answered). The search may be given `max_conflicts`: past it, it says
"UNKNOWN" — a SEARCHER's limit, never a verdict (the caller labels the claim UNSEARCHED, not OPEN).

CNF: clauses of nonzero integers (DIMACS). `normalize` drops duplicate literals inside a clause (the checker's `unk`
would see a duplicate as two unknowns) and is the formula the certificate refers to.
"""
import heapq


def normalize(cnf):
    out = []
    for c in cnf:
        seen, cc = set(), []
        for x in c:
            if x not in seen:
                seen.add(x)
                cc.append(x)
        out.append(cc)
    return out


def _luby(i):
    k = 1
    while (1 << k) - 1 < i:
        k += 1
    while (1 << k) - 1 != i:
        i -= (1 << (k - 1)) - 1
        k = 1
        while (1 << k) - 1 < i:
            k += 1
    return 1 << (k - 1)


def solve(cnf, max_conflicts=None, proof=True, on_model=None):
    """cnf: list of clauses of nonzero ints, already `normalize`d (its clause k has id k + 1).
    -> ("SAT", model {var: bool}) | ("UNSAT", steps) | ("UNKNOWN", conflicts). `steps` as zlrat.check takes them,
    literals as DIMACS ints.

    `on_model` (2026-12-24, znumjointsearch): a caller that knows MORE than the clauses say is shown every model
    before it is returned, and may answer with clauses the model breaks (over the formula's own variables); the
    search goes on with them, keeping what it has learned. With `on_model` NO certificate is written (the added
    clauses are not in `cnf`, so the steps would refer to nothing a checker holds): an "UNSAT" of such a run is a
    SEARCH RESULT only, and the caller who wants a checked "no" solves `cnf` plus the clauses it gave once more,
    plainly. Without `on_model` nothing here is different."""
    if on_model is not None:
        proof = False
    nvars = max((abs(x) for c in cnf for x in c), default=0)
    clauses = {}                                   # id -> list of literals
    watches = {}                                   # literal -> list of clause ids watching it
    val = [0] * (nvars + 1)                        # 0 unassigned, 1 true, -1 false (of the variable)
    level = [0] * (nvars + 1)
    reason = [0] * (nvars + 1)                     # clause id, 0 for a decision
    pos = [0] * (nvars + 1)                        # position on the trail
    trail, lim = [], []                            # trail of literals; lim[d] = trail length at decision level d+1
    activity = [0.0] * (nvars + 1)
    phase = [False] * (nvars + 1)
    inc = [1.0]
    heap = [(0.0, v) for v in range(1, nvars + 1)]
    heapq.heapify(heap)
    steps = []
    next_id = [len(cnf) + 1]

    def value(x):
        v = val[abs(x)]
        return v if x > 0 else -v

    def assign(x, cid):
        v = abs(x)
        val[v] = 1 if x > 0 else -1
        level[v] = len(lim)
        reason[v] = cid
        pos[v] = len(trail)
        trail.append(x)

    def watch(cid):
        c = clauses[cid]
        for x in c[:2]:
            watches.setdefault(x, []).append(cid)

    def level0_closure(lits, used):
        """the reasons of every level-0 literal false in `lits`, and recursively of their antecedents"""
        stack = [abs(x) for x in lits if level[abs(x)] == 0 and val[abs(x)] != 0]
        seen = set()
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            r = reason[v]
            if r:
                used.add(r)
                stack.extend(abs(y) for y in clauses[r] if abs(y) != v)

    def hints_for(used, conflict):
        return sorted((r for r in used if r != conflict), key=lambda r: _implied_pos(r)) + [conflict]

    def _implied_pos(r):
        # the literal a reason clause implied is its only TRUE literal; order by when it was put on the trail
        return min(pos[abs(y)] for y in clauses[r] if value(y) == 1)

    def emit_empty(conflict):
        used = {conflict}
        level0_closure(clauses[conflict], used)
        if proof:
            steps.append(("add", next_id[0], [], hints_for(used, conflict)))
        return ("UNSAT", steps)

    def propagate():
        qi = [len(trail) - 1 if trail else 0]
        head = qhead[0]
        while head < len(trail):
            x = trail[head]
            head += 1
            nx = -x                                # clauses watching -x may lose their watch
            ws = watches.get(nx, [])
            i = 0
            while i < len(ws):
                cid = ws[i]
                c = clauses[cid]
                if c[0] == nx:
                    c[0], c[1] = c[1], c[0]
                if value(c[0]) == 1:
                    i += 1
                    continue
                for k in range(2, len(c)):
                    if value(c[k]) != -1:
                        c[1], c[k] = c[k], c[1]
                        ws[i] = ws[-1]
                        ws.pop()
                        watches.setdefault(c[1], []).append(cid)
                        break
                else:
                    if value(c[0]) == -1:
                        qhead[0] = head
                        return cid
                    assign(c[0], cid)
                    i += 1
        qhead[0] = head
        del qi
        return 0

    qhead = [0]
    # --- the formula
    for k, c in enumerate(cnf):
        cid = k + 1
        if not c:
            if proof:
                steps.append(("add", next_id[0], [], [cid]))
            return ("UNSAT", steps)
        if any(-x in c for x in c):
            continue                               # a tautology never propagates; its id stays in the checker's DB
        clauses[cid] = list(c)
        if len(c) == 1:
            x = c[0]
            if value(x) == -1:
                used = {cid}
                level0_closure([x], used)
                if proof:
                    steps.append(("add", next_id[0], [], hints_for(used, cid)))
                return ("UNSAT", steps)
            if value(x) == 0:
                assign(x, cid)
        else:
            watch(cid)
    conflict = propagate()
    if conflict:
        return emit_empty(conflict)

    conflicts, restart_no, until_restart = 0, 1, 100 * _luby(1)
    while True:
        # --- decide
        v = 0
        while heap:
            a, cand = heapq.heappop(heap)
            if val[cand] == 0 and -a == activity[cand]:
                v = cand
                break
            if val[cand] == 0 and -a != activity[cand]:
                heapq.heappush(heap, (-activity[cand], cand))
        if not v:
            for cand in range(1, nvars + 1):
                if val[cand] == 0:
                    v = cand
                    break
        if not v:
            model = {u: val[u] == 1 for u in range(1, nvars + 1)}
            more = on_model(model) if on_model is not None else None
            if not more:
                return ("SAT", model)
            while lim:                             # back to level 0, as a restart does; phases are kept
                t = lim.pop()
                while len(trail) > t:
                    y = trail.pop()
                    u = abs(y)
                    phase[u] = y > 0
                    val[u] = 0
                    reason[u] = 0
                    heapq.heappush(heap, (-activity[u], u))
            qhead[0] = len(trail)
            for c in more:
                c = list(dict.fromkeys(c))
                if not c or any(-x in c for x in c):
                    if not c:
                        return ("UNSAT", steps)
                    continue
                cid = next_id[0]
                next_id[0] += 1
                c.sort(key=lambda x: value(x) == -1)       # the literals not false at level 0 first: they are watched
                clauses[cid] = c
                if value(c[0]) == -1:
                    return emit_empty(cid)
                if len(c) == 1 or value(c[1]) == -1:
                    if len(c) > 1:
                        watch(cid)
                    if value(c[0]) == 0:
                        assign(c[0], cid)
                else:
                    watch(cid)
            conflict = propagate()
            if conflict:
                return emit_empty(conflict)
            continue
        lim.append(len(trail))
        assign(v if phase[v] else -v, 0)
        while True:
            conflict = propagate()
            if not conflict:
                break
            conflicts += 1
            if not lim:
                return emit_empty(conflict)
            if max_conflicts is not None and conflicts > max_conflicts:
                return ("UNKNOWN", conflicts)
            # --- first-UIP analysis
            cur = len(lim)
            learned, used, seen = [], {conflict}, set()
            counter = 0
            c = clauses[conflict]
            i = len(trail) - 1
            p = None
            while True:
                for y in c:
                    u = abs(y)
                    if u in seen or (p is not None and y == p):
                        continue
                    if level[u] == 0:
                        continue                   # false at level 0: its reasons go into the hints below
                    seen.add(u)
                    activity[u] += inc[0]
                    heapq.heappush(heap, (-activity[u], u))
                    if level[u] == cur:
                        counter += 1
                    else:
                        learned.append(y)
                while abs(trail[i]) not in seen:
                    i -= 1
                p = trail[i]
                u = abs(p)
                seen.discard(u)
                counter -= 1
                i -= 1
                if counter == 0:
                    break
                c = clauses[reason[u]]
                used.add(reason[u])
            learned.insert(0, -p)
            for cid in list(used):
                level0_closure(clauses[cid], used)
            cid = next_id[0]
            next_id[0] += 1
            if proof:
                steps.append(("add", cid, list(learned), hints_for(used, conflict)))
            inc[0] *= 1.05
            if inc[0] > 1e100:
                for u in range(1, nvars + 1):
                    activity[u] *= 1e-100
                inc[0] *= 1e-100
                heap = [(-activity[u], u) for u in range(1, nvars + 1)]
                heapq.heapify(heap)
            # --- backjump
            bl = max((level[abs(y)] for y in learned[1:]), default=0)
            while len(lim) > bl:
                t = lim.pop()
                while len(trail) > t:
                    y = trail.pop()
                    u = abs(y)
                    phase[u] = y > 0
                    val[u] = 0
                    reason[u] = 0
                    heapq.heappush(heap, (-activity[u], u))
            qhead[0] = len(trail)
            clauses[cid] = learned
            if len(learned) == 1:
                assign(learned[0], cid)
            else:
                # the second watch is the literal of the backjump level
                j = max(range(1, len(learned)), key=lambda k: level[abs(learned[k])])
                learned[1], learned[j] = learned[j], learned[1]
                watch(cid)
                assign(learned[0], cid)
            until_restart -= 1
        if until_restart <= 0 and lim:
            restart_no += 1
            until_restart = 100 * _luby(restart_no)
            while lim:
                t = lim.pop()
                while len(trail) > t:
                    y = trail.pop()
                    u = abs(y)
                    phase[u] = y > 0
                    val[u] = 0
                    reason[u] = 0
                    heapq.heappush(heap, (-activity[u], u))
            qhead[0] = len(trail)


# ------------------------------------------------------------------ ZTL formulas -> CNF (Tseitin)
def tseitin(phi, fixed):
    """phi: a kernel AST (atoms, "T"/"F", ("not", a), (op, a, b) for op in ztl.OPS2). fixed: atom -> "T"/"F" for the
    clean atoms; every other atom is free. Each gate's clauses are read off ZTL's OWN table on {T, F} (ztl.OPS1/OPS2),
    so the encoding is the classical reading of exactly these connectives. -> (cnf, root_var, atom_var)."""
    from ztl import OPS1, OPS2, T, F
    nv = [0]
    cnf, atom_var, memo = [], {}, {}

    def new():
        nv[0] += 1
        return nv[0]

    def enc(p):
        if isinstance(p, str):
            if p == T or p == F:
                key = ("const", p)
                if key not in memo:
                    v = new()
                    cnf.append([v] if p == T else [-v])
                    memo[key] = v
                return memo[key]
            if p not in atom_var:
                v = new()
                atom_var[p] = v
                if p in fixed:
                    cnf.append([v] if fixed[p] == T else [-v])
            return atom_var[p]
        key = p
        if key in memo:
            return memo[key]
        if p[0] == "not":
            a = enc(p[1])
            o = new()
            for va in (T, F):
                out = OPS1["not"](va)
                cnf.append([(-a if va == T else a), (o if out == T else -o)])
        else:
            a, b = enc(p[1]), enc(p[2])
            o = new()
            f = OPS2[p[0]]
            for va in (T, F):
                for vb in (T, F):
                    out = f(va, vb)
                    cnf.append([(-a if va == T else a), (-b if vb == T else b), (o if out == T else -o)])
        memo[key] = o
        return o

    root = enc(phi)
    return cnf, root, atom_var


def can_be(phi, fixed, target, max_conflicts=None):
    """Can a completion of the free atoms make phi == target ("T"/"F")?
    -> ("YES", filling) | ("NO", (cnf, steps)) | ("UNKNOWN", conflicts). The filling and the certificate are NOT
    checked here — the caller checks them (ev; zlrat.check_formula)."""
    from ztl import T
    cnf, root, av = tseitin(phi, fixed)
    cnf = normalize(cnf + [[root] if target == T else [-root]])
    r = solve(cnf, max_conflicts)
    if r[0] == "SAT":
        m = r[1]
        return "YES", {a: ("T" if m.get(v, False) else "F") for a, v in av.items() if a not in fixed}
    if r[0] == "UNSAT":
        return "NO", (cnf, r[1])
    return "UNKNOWN", r[1]
