# A reader of .bnet files (targets, factors; operators & | ! and brackets; constants true / false / 1 / 0).
# The files are downloaded data: they are tokenised and parsed here, never evaluated as code.
import re, sys
sys.setrecursionlimit(20000)      # some models nest brackets a few thousand deep
TOK = re.compile(r"\s*([A-Za-z_][A-Za-z0-9_]*|[&|!()]|[01])")

def parse(text):
    """-> ('var', name) | ('const', bool) | ('not', a) | ('and', a, b) | ('or', a, b)"""
    toks, i = [], 0
    text = text.strip()
    while i < len(text):
        m = TOK.match(text, i)
        if not m: raise ValueError(f"cannot read {text[i:i + 20]!r}")
        toks.append(m.group(1)); i = m.end()
    pos = 0
    def peek(): return toks[pos] if pos < len(toks) else None
    def eat():
        nonlocal pos; pos += 1; return toks[pos - 1]
    def atom():
        t = eat()
        if t == "(":
            e = disj()
            if eat() != ")": raise ValueError("bracket")
            return e
        if t == "!": return ("not", atom())
        if t in ("1", "true", "TRUE", "True"): return ("const", True)
        if t in ("0", "false", "FALSE", "False"): return ("const", False)
        if t in "&|)": raise ValueError(f"unexpected {t}")
        return ("var", t)
    def conj():
        e = atom()
        while peek() == "&": eat(); e = ("and", e, atom())
        return e
    def disj():
        e = conj()
        while peek() == "|": eat(); e = ("or", e, conj())
        return e
    e = disj()
    if pos != len(toks): raise ValueError("trailing text")
    return e

def load(path):
    """-> ({target: tree}, [inputs]); an input is a name that is read and has no line of its own, or whose line is itself"""
    rules = {}
    for line in open(path, encoding="utf-8"):
        line = line.strip()
        if not line or line.startswith("#") or line.lower().replace(" ", "").startswith("targets,"): continue
        name, _, expr = line.partition(",")
        rules[name.strip()] = parse(expr)
    read = set()
    for t in rules.values(): read |= names(t)
    inputs = sorted((read - set(rules)) | {n for n, t in rules.items() if t == ("var", n)})
    for n in inputs: rules.pop(n, None)
    return rules, inputs

def names(t):
    if t[0] == "var": return {t[1]}
    if t[0] == "const": return set()
    return set().union(*(names(x) for x in t[1:]))

def value(t, v):
    if t[0] == "var": return v[t[1]]
    if t[0] == "const": return t[1]
    if t[0] == "not": return not value(t[1], v)
    if t[0] == "and": return value(t[1], v) and value(t[2], v)
    return value(t[1], v) or value(t[2], v)

def text(t):
    """the tree in the judge's notation"""
    if t[0] == "var": return t[1]
    if t[0] == "not": return "~" + text(t[1]) if t[1][0] in ("var", "not") else "~(" + text(t[1]) + ")"
    op = " & " if t[0] == "and" else " | "
    return "(" + text(t[1]) + op + text(t[2]) + ")"

def components(rules):
    """strongly connected components of 'x reads y' (iterative Tarjan), as lists"""
    graph = {n: sorted(names(t) & set(rules)) for n, t in rules.items()}
    index, low, on, stack, out, k = {}, {}, set(), [], [], 0
    for root in graph:
        if root in index: continue
        work = [(root, iter(graph[root]))]; index[root] = low[root] = k; k += 1; stack.append(root); on.add(root)
        while work:
            n, it = work[-1]
            for m in it:
                if m not in index:
                    index[m] = low[m] = k; k += 1; stack.append(m); on.add(m); work.append((m, iter(graph[m]))); break
                if m in on: low[n] = min(low[n], index[m])
            else:
                work.pop()
                if work: low[work[-1][0]] = min(low[work[-1][0]], low[n])
                if low[n] == index[n]:
                    c = []
                    while True:
                        m = stack.pop(); on.discard(m); c.append(m)
                        if m == n: break
                    out.append(c)
    return out
