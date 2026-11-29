"""Independent integer replay of the Lean three-exception tables. Run with python3 -I -B."""
import ast
import hashlib
import itertools
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT.joinpath("research", "lean_three_exc", "ThreeExc", "ThreeExcCertData.lean")
LOCK = ROOT.joinpath("research", "THREE_TYPE_LOCKED.md")
PAPER = ROOT.joinpath("papers", "three_type_chores_efx")


def require(test, message):
    if not test:
        raise ValueError(message)


# Parse the actual Lean constructors. Consume every token in each definition.
TOKEN = re.compile(r"\s*(\.node|\.leaf|true|false|-?[0-9]+|[()\[\],⟨⟩])")


def parse(body):
    pos = 0
    tokens = []
    while pos < len(body):
        match = TOKEN.match(body, pos)
        require(match, f"unexpected Lean syntax at {body[pos:pos+30]!r}")
        tokens.append(match[1])
        pos = match.end()
    it = iter(tokens)
    current = next(it)

    def take():
        nonlocal current
        token = current
        current = next(it, None)
        return token

    def value():
        token = take()
        if token in ("(", "[", "⟨"):
            end = {"(": ")", "[": "]", "⟨": "⟩"}[token]
            if current in (".node", ".leaf"):
                tag = take()
                result = (tag, *(value() for _ in range(3 if tag == ".node" else 1)))
            else:
                fields = []
                if current != end:
                    fields.append(value())
                while current == ",":
                    take()
                    fields.append(value())
                result = fields if token == "[" else tuple(fields)
            require(take() == end, "unbalanced Lean constructor")
            return result
        if token in ("true", "false"):
            return token == "true"
        return int(token)

    result = value()
    require(current is None, "unconsumed certificate input")
    return result


def row_walls(d, i):
    mixed, t, _, _, small = d
    return [(-1, 0, 0), (0, -1, int(mixed and i == 2 and t == 0))] + (
        [(0, 1, -1)] if i == small else []) + ([(1, 0, 0)] if mixed and i == 2 else [])


def deletion_margins(d, seed, i):
    mixed, t, pad, _, _ = d
    counts, owners = seed
    virtual = not mixed or pad == 1 or (t == 1 and owners[2] != i)
    # Evaluate literal bundle differences on the three coordinate basis vectors.
    rows = []
    for x, y, u in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        z = t*u + y
        rows.append(((u, 0, x, z), (u, x, 0, z),
                     (u, u, u, z) if mixed else (u, x, y, 0))[i])
    bags = [[counts[j], *(int(o == j) for o in owners)] for j in range(3)]
    for j, item in itertools.product(range(3), range(4)):
        if bags[i][item] or (item == 0 and virtual):
            yield tuple(sum((a-b)*v for a, b, v in zip(bags[i], bags[j], row)) - row[item]
                        for row in rows)


def nat(n):
    return type(n) is int and n >= 0


def check_tree(d, i, tr, active, metrics):
    if tr[0] == ".node":
        _, wall, left, right = tr
        require(len(wall) == 3 and all(type(v) is int for v in wall), "invalid split")
        return (check_tree(d, i, left, active+[wall], metrics) +
                check_tree(d, i, right, active+[tuple(-v for v in wall)], metrics))
    require(tr[0] == ".leaf", "unknown tree")
    survivors = set()
    mixed, t, g, r, small = d
    for seed, witnesses in tr[1]:
        counts, owners = seed
        require(len(counts) == len(owners) == 3 and all(map(nat, counts)), "invalid seed")
        require(sum(counts) == 2*t+3*g+r, "wrong bulk supply")
        require(all(nat(o) and o < 3 for o in owners), "invalid owner")
        require(not mixed or 2 not in owners[:2], "A/B ownership")
        require(seed not in survivors, "duplicate survivor")
        survivors.add(seed)
        if mixed and small == 0 and i == 2:
            require(owners[2] != 2 or (counts[2] == 0 and g == 0), "zero bulk ray")
            # The mirror exchanges observers 0 and 1 and also names A and B.
            swap = (1, 0, 2)
            mo = tuple(swap[owners[swap[e]]] for e in range(3))
            mc = tuple(counts[swap[j]] for j in range(3))
            require(2 not in mo[:2] and (mo[2] != 2 or (mc[2] == 0 and g == 0)), "mirror ray")
        for form, (m, slack, weights) in zip(deletion_margins(d, seed, i), witnesses, strict=True):
            require(nat(m) and m > 0 and nat(slack), "invalid multiplier")
            require(len(weights) == len(active) and all(map(nat, weights)), "invalid weights")
            weighted = tuple(sum(w*f[a] for w, f in zip(weights, active)) for a in range(3))
            require(weighted == (m*form[0], m*form[1], m*form[2]+slack), "Farkas identity")
            metrics["identities"] += 1
    require(survivors, "empty leaf")
    return [survivors]


def main():
    module = ast.parse(Path(__file__).read_text())
    require(not any(isinstance(n, ast.Div) or
                    isinstance(n, ast.Constant) and isinstance(n.value, (float, complex)) or
                    isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and
                    n.func.id in {"float", "complex"}
                    for n in ast.walk(module)), "noninteger arithmetic")
    src = DATA.read_text()
    names = re.search(r"def certificates : List Entry := \[([^\]]+)\]", src)[1].split(",")
    defs = re.findall(r"^def (domain\d+) : Entry := (.*?)(?=\n\ndef )", src, re.M | re.S)
    require(names == [name for name, _ in defs] and len(set(names)) == 21, "entry list")
    expected = {(False, 0, 0, r, 3) for r in range(3)} | {
        (True, t, g, r, s) for t, g, r, s in itertools.product(range(2), range(2), range(3), (0, 2))
        if t or s == 0}
    metrics = {"identities": 0}
    nseed = nleaf = maxleaf = triples = rays = 0
    for _, body in defs:
        d, trees = parse(body)
        expected.remove(d)
        require(len(trees) == 3, "missing row")
        rows = [check_tree(d, i, tr, row_walls(d, i), metrics) for i, tr in enumerate(trees)]
        nseed += len(set.union(*(leaf for row in rows for leaf in row)))
        nleaf += sum(map(len, rows))
        maxleaf = max(maxleaf, *map(len, rows))
        for a, b, c in itertools.product(*rows):
            require(a & b & c, f"empty leaf triple in {d}")
            triples += 1
        if d[0] and d[-1] == 0:
            require(len(rows[2]) == 1, "row-two leaf count")
            rays += 2
    require(not expected and (nseed, nleaf, maxleaf, rays) == (41, 86, 4, 24), "domain census")
    hashes = re.findall(r"^([a-f0-9]{64})  (\S+)$", LOCK.read_text(), re.M)
    require(len(hashes) == len(set(name for _, name in hashes)) == 11, "lock record")
    for digest, name in hashes:
        require(hashlib.sha256(PAPER.joinpath(name).read_bytes()).hexdigest() == digest, name)
    print(f"21 domains, {nseed} seeds, {nleaf} leaves, at most {maxleaf} per tree")
    print(f"{metrics['identities']} Farkas identities, {triples} leaf triples, {rays} ray domains including mirrors")
    print("11/11 locked SHA-256 hashes verified. Integer AST check passed.")


if __name__ == "__main__":
    main()
