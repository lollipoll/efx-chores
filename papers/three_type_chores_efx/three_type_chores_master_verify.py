#!/usr/bin/env python3
r"""Standalone Zero-Import, Zero-Float Master Verifier for Paper 1:
  "Exact Three-Type Dichotomy and Four-Type Unbounded-Imbalance Transition
   for Three-Agent Additive Chore EFX_0"

ZERO external imports (pure Python 3 stdlib only), ZERO floating-point arithmetic!
Independently certifies EVERY computational and finite claim in the manuscript:
  1. Exact 250-case homogeneous Farkas decision-tree certificate audit (matching Lean 4 CertData).
  2. Independent exact rational (Fraction) Sutherland-Hodgman polygon decomposition over
     0 <= x <= y <= 1 (area = 1/2) across all 250 cases + concrete integer EFX_0 realizations.
  3. Constructive Shared-Cheapest Insertion + Cheapest-Bundle Normalization stress test
     (zeros, ties, arbitrary nonnegative costs).
  4. Theorem 2 (T = 4 Unbounded-Imbalance Phase Transition): constructive EFX_0 witness for
     M in {1, 2, 15, 20, 50, 100} AND exhaustive enumeration over all allocations at M = 15, 16.
  5. Theorem 3 (Positive Integral m = 7 Algorithmic Obstructions): exhaustive check of
     MINIMUM, MAXIMUM, RECUT, plus the m = 6 envy-cycle and m = 9 triple-padding counterexamples.
  6. AST self-audit confirming zero float literals and zero true-division (ast.Div) operators.

Run: python3 -I -B three_type_chores_master_verify.py
"""

import ast
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
from random import Random
import re
import sys
from time import monotonic_ns

sys.dont_write_bytecode = True

PROFILES = (
    ((0, 1, 2), (1, 0, 2), (2, 0, 1)),  # Profile 0 (non-cyclic)
    ((0, 1, 2), (1, 2, 0), (2, 0, 1)),  # Profile 1 (cyclic)
)


# ==============================================================================
# 0. Exact Strong EFX_0 Primitives (Pure Integer Arithmetic)
# ==============================================================================

def bundle_cost(row, bundle):
    return sum(row[e] for e in bundle)


def is_efx0(costs, bundles):
    """Exact complete strong EFX_0 check for 3 additive chore agents (all nonnegative costs)."""
    n = len(costs)
    for i in range(n):
        row = costs[i]
        own = bundle_cost(row, bundles[i])
        for e in bundles[i]:
            trimmed = own - row[e]
            for j in range(n):
                if j != i and trimmed > bundle_cost(row, bundles[j]):
                    return False
    return True


def expand_type_alloc(rows, bundles):
    """Expand a 3-agent type-count allocation into concrete item costs and bundles."""
    m_per_type = [sum(b[t] for b in bundles) for t in range(len(rows[0]))]
    item_types = []
    for t, cnt in enumerate(m_per_type):
        item_types.extend([t] * cnt)
    costs = tuple(tuple(rows[i][t] for t in item_types) for i in range(3))
    offsets = [0] * len(rows[0])
    cur = 0
    for t, cnt in enumerate(m_per_type):
        offsets[t] = cur
        cur += cnt
    item_bundles = [[], [], []]
    for t in range(len(rows[0])):
        pos = offsets[t]
        for j in range(3):
            for _ in range(bundles[j][t]):
                item_bundles[j].append(pos)
                pos += 1
    return costs, tuple(frozenset(b) for b in item_bundles)


def efx_forms_for(prof_id, c_tuple, sa, i):
    """Exact homogeneous EFX_0 linear forms (a, b, c) in agent i's ordered basis (o0, o1, o2)."""
    ord_i = PROFILES[prof_id][i]
    bi = sa[i]
    padded = tuple(c >= 3 for c in c_tuple)
    ch = None
    for t in ord_i:
        if padded[t] or bi[t] > 0:
            ch = t
            break
    if ch is None:
        return []
    forms = []
    for j in range(3):
        if j == i:
            continue
        bj = sa[j]
        coefs = [bi[t] - bj[t] - (1 if t == ch else 0) for t in range(3)]
        forms.append((coefs[ord_i[0]], coefs[ord_i[1]], coefs[ord_i[2]]))
    return forms


# ==============================================================================
# 1. Audit 1: Exact 250-Case Homogeneous Farkas Decision-Tree Verification
# ==============================================================================

def sum_weighted_triples(ws, active):
    sa = sb = sc = 0
    for w, (a, b, c) in zip(ws, active):
        assert isinstance(w, int) and w >= 0
        sa += w * a
        sb += w * b
        sc += w * c
    return (sa, sb, sc)


def check_farkas_tree(prof_id, c_tuple, cands, i, active, node):
    """Independently verify every leaf Farkas identity and return list of leaf candidate lists."""
    if node["type"] == "leaf":
        cids = []
        for entry in node["entries"]:
            cid = entry["cid"]
            assert 0 <= cid < len(cands)
            cids.append(cid)
            forms = efx_forms_for(prof_id, c_tuple, cands[cid], i)
            fwits = entry["fwits"]
            assert len(fwits) == len(forms)
            for fw, (ta, tb, tc) in zip(fwits, forms):
                M = fw["M"]
                D = fw["D"]
                ws = fw["ws"]
                assert isinstance(M, int) and M > 0
                assert isinstance(D, int) and D >= 0
                assert len(ws) == len(active)
                got = sum_weighted_triples(ws, active)
                exp = (M * ta, M * tb, M * tc + D)
                assert got == exp, f"Farkas mismatch: {got} != {exp}"
        return [cids]
    assert node["type"] == "split"
    a, b, c = node["line"]
    left = check_farkas_tree(prof_id, c_tuple, cands, i, active + [(a, b, c)], node["le"])
    right = check_farkas_tree(prof_id, c_tuple, cands, i, active + [(-a, -b, -c)], node["ge"])
    return left + right


def parse_lean_certdata(lean_path):
    """Parse all 250 CaseCert entries directly from ThreeTypeChoresEFX/CertData.lean."""
    text = lean_path.read_text(encoding="utf-8")
    tokens = re.findall(r"DecTree\.leaf|DecTree\.split|-?\d+|[⟨⟩\[\]\(\),]", text)
    pos = 0
    n = len(tokens)

    def peek():
        return tokens[pos] if pos < n else None

    def eat(expected=None):
        nonlocal pos
        tok = tokens[pos]
        if expected is not None:
            assert tok == expected, f"Expected {expected}, got {tok} at token {pos}"
        pos += 1
        return tok

    def parse_int():
        if peek() == "(":
            eat("(")
            v = int(eat())
            eat(")")
            return v
        return int(eat())

    def parse_int_list():
        eat("[")
        out = []
        if peek() != "]":
            out.append(parse_int())
            while peek() == ",":
                eat(",")
                out.append(parse_int())
        eat("]")
        return out

    def parse_triple():
        eat("(")
        a = parse_int()
        eat(",")
        b = parse_int()
        eat(",")
        c = parse_int()
        eat(")")
        return (a, b, c)

    def parse_seed_alloc():
        eat("(")
        b0 = parse_triple()
        eat(",")
        b1 = parse_triple()
        eat(",")
        b2 = parse_triple()
        eat(")")
        return (b0, b1, b2)

    def parse_cands():
        eat("[")
        out = []
        if peek() != "]":
            out.append(parse_seed_alloc())
            while peek() == ",":
                eat(",")
                out.append(parse_seed_alloc())
        eat("]")
        return out

    def parse_farkas():
        eat("⟨")
        M = parse_int()
        eat(",")
        D = parse_int()
        eat(",")
        ws = parse_int_list()
        eat("⟩")
        return {"M": M, "D": D, "ws": ws}

    def parse_farkas_list():
        eat("[")
        out = []
        if peek() != "]":
            out.append(parse_farkas())
            while peek() == ",":
                eat(",")
                out.append(parse_farkas())
        eat("]")
        return out

    def parse_tree():
        if peek() == "(":
            eat("(")
            t = parse_tree()
            eat(")")
            return t
        kind = eat()
        if kind == "DecTree.leaf":
            eat("[")
            entries = []
            if peek() != "]":
                while True:
                    eat("(")
                    cid = parse_int()
                    eat(",")
                    fwits = parse_farkas_list()
                    eat(")")
                    entries.append({"cid": cid, "fwits": fwits})
                    if peek() == ",":
                        eat(",")
                    else:
                        break
            eat("]")
            return {"type": "leaf", "entries": entries}
        assert kind == "DecTree.split", f"Unexpected tree token {kind}"
        line = parse_triple()
        le_child = parse_tree()
        ge_child = parse_tree()
        return {"type": "split", "line": line, "le": le_child, "ge": ge_child}

    cases = []
    while pos < n:
        if peek() == "⟨":
            eat("⟨")
            pid = parse_int(); eat(",")
            c0 = parse_int(); eat(",")
            c1 = parse_int(); eat(",")
            c2 = parse_int(); eat(",")
            s0 = parse_int(); eat(",")
            s1 = parse_int(); eat(",")
            s2 = parse_int(); eat(",")
            cands = parse_cands(); eat(",")
            t0 = parse_tree(); eat(",")
            t1 = parse_tree(); eat(",")
            t2 = parse_tree()
            eat("⟩")
            cases.append({
                "profId": pid,
                "counts": (c0, c1, c2),
                "seed": (s0, s1, s2),
                "cands": cands,
                "trees": (t0, t1, t2),
            })
        else:
            pos += 1
    return cases


def audit_1_farkas_certs(lean_cert_path):
    data = parse_lean_certdata(lean_cert_path)
    assert len(data) == 250
    seen_keys = set()
    total_cands = 0
    total_leaves = 0
    max_leaves = 0
    base_cone = [(-1, 0, 0), (1, -1, 0), (0, 1, -1)]
    for case in data:
        pid = case["profId"]
        c_tuple = tuple(case["counts"])
        s_tuple = tuple(case["seed"])
        key = (pid, c_tuple)
        assert key not in seen_keys
        seen_keys.add(key)
        for c, s in zip(c_tuple, s_tuple):
            assert s <= c and (c - s) % 3 == 0 and (c >= 3 or s == c)
        cands = [tuple(tuple(b) for b in sa) for sa in case["cands"]]
        total_cands += len(cands)
        for sa in cands:
            for t in range(3):
                assert sa[0][t] + sa[1][t] + sa[2][t] == s_tuple[t]
        leaf_lists = []
        for i in range(3):
            leaves = check_farkas_tree(pid, c_tuple, cands, i, base_cone, case["trees"][i])
            total_leaves += len(leaves)
            if len(leaves) > max_leaves:
                max_leaves = len(leaves)
            leaf_lists.append(leaves)
        for m0 in leaf_lists[0]:
            s0 = set(m0)
            for m1 in leaf_lists[1]:
                s01 = s0 & set(m1)
                if not s01:
                    raise AssertionError(f"Empty leaf intersection (0,1) on {key}")
                for m2 in leaf_lists[2]:
                    assert s01 & set(m2), f"Empty leaf intersection (0,1,2) on {key}"
    expected_keys = {(pid, c) for pid in (0, 1) for c in product(range(1, 6), repeat=3)}
    assert seen_keys == expected_keys
    print(f"[Audit 1 PASS] 250/250 homogeneous Farkas trees certified directly from CertData.lean "
          f"(total cands={total_cands}, total leaves={total_leaves}, max leaves/tree={max_leaves})")
    return data


# ==============================================================================
# 2. Audit 2: Independent Exact Sutherland-Hodgman Polygon Decomposition (Fraction)
# ==============================================================================

def clip_polygon_halfplane(poly, a, b, c):
    """Clip convex polygon by a*x + b*y + c <= 0 in exact Fraction arithmetic."""
    if not poly:
        return []
    out = []
    n = len(poly)
    for idx in range(n):
        p1 = poly[idx]
        p2 = poly[(idx + 1) % n]
        v1 = a * p1[0] + b * p1[1] + c
        v2 = a * p2[0] + b * p2[1] + c
        in1 = v1 <= 0
        in2 = v2 <= 0
        if in1 and in2:
            out.append(p2)
        elif in1 and not in2:
            t = Fraction(v1, v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
        elif not in1 and in2:
            t = Fraction(v1, v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
            out.append(p2)
    # Remove duplicate consecutive vertices
    cleaned = []
    for pt in out:
        if not cleaned or cleaned[-1] != pt:
            cleaned.append(pt)
    if len(cleaned) > 1 and cleaned[0] == cleaned[-1]:
        cleaned.pop()
    return cleaned if len(cleaned) >= 3 else []


def polygon_area2(poly):
    """Twice the exact signed area of a convex polygon (Fraction)."""
    if len(poly) < 3:
        return Fraction(0)
    total = Fraction(0)
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        total += x1 * y2 - x2 * y1
    return abs(total)


def polygon_centroid(poly):
    n = len(poly)
    sx = sum(p[0] for p in poly)
    sy = sum(p[1] for p in poly)
    return (Fraction(sx, n), Fraction(sy, n))


def exact_polygon_cells_for_agent(prof_id, c_tuple, cands, i):
    """Exact Sutherland-Hodgman arrangement decomposition of 0 <= x <= y <= 1."""
    base_tri = [(Fraction(0), Fraction(0)), (Fraction(0), Fraction(1)), (Fraction(1), Fraction(1))]
    lines = set()
    cand_forms = []
    for sa in cands:
        fms = efx_forms_for(prof_id, c_tuple, sa, i)
        cand_forms.append(fms)
        for a, b, c in fms:
            if a != 0 or b != 0:
                g = gcd(gcd(abs(a), abs(b)), abs(c))
                a0, b0, c0 = a // g, b // g, c // g
                if a0 < 0 or (a0 == 0 and b0 < 0):
                    a0, b0, c0 = -a0, -b0, -c0
                lines.add((a0, b0, c0))
    cells = [base_tri]
    for a, b, c in sorted(lines):
        nxt = []
        for poly in cells:
            p_le = clip_polygon_halfplane(poly, a, b, c)
            p_ge = clip_polygon_halfplane(poly, -a, -b, -c)
            if p_le and polygon_area2(p_le) > 0:
                nxt.append(p_le)
            if p_ge and polygon_area2(p_ge) > 0:
                nxt.append(p_ge)
        cells = nxt
    assert sum(polygon_area2(p) for p in cells) == Fraction(1), "Cell areas must sum to 1/2 (area2 = 1)"
    mask_to_pt = {}
    for poly in cells:
        cx, cy = polygon_centroid(poly)
        mask = 0
        for cid, fms in enumerate(cand_forms):
            if all(a * cx + b * cy + c <= 0 for a, b, c in fms):
                mask |= (1 << cid)
        assert mask != 0, f"Uncovered cell at {(cx, cy)}"
        mask_to_pt.setdefault(mask, (cx, cy))
    return len(cells), mask_to_pt


def audit_2_sutherland_hodgman(data):
    total_cells = 0
    realized_checks = 0
    for case in data:
        pid = case["profId"]
        c_tuple = tuple(case["counts"])
        s_tuple = tuple(case["seed"])
        cands = [tuple(tuple(b) for b in sa) for sa in case["cands"]]
        agent_masks = []
        for i in range(3):
            ncells, mdict = exact_polygon_cells_for_agent(pid, c_tuple, cands, i)
            total_cells += ncells
            agent_masks.append(mdict)
        # Verify every triple of cell masks intersects & check concrete integer EFX_0 realization
        checked_cids = set()
        for m0, pt0 in agent_masks[0].items():
            for m1, pt1 in agent_masks[1].items():
                m01 = m0 & m1
                assert m01 != 0
                for m2, pt2 in agent_masks[2].items():
                    common = m01 & m2
                    assert common != 0
                    cid = (common & -common).bit_length() - 1
                    if cid not in checked_cids:
                        checked_cids.add(cid)
                        # Scale rational centroids to positive integers and test padded allocation
                        rows = []
                        for i, (cx, cy) in enumerate((pt0, pt1, pt2)):
                            d = cx.denominator * cy.denominator // gcd(cx.denominator, cy.denominator)
                            vals = (int(cx * d), int(cy * d), d)
                            row = [0, 0, 0]
                            for t, val in zip(PROFILES[pid][i], vals):
                                row[t] = val
                            rows.append(tuple(row))
                        pad = tuple((c - s) // 3 for c, s in zip(c_tuple, s_tuple))
                        padded_sa = tuple(tuple(b[t] + pad[t] for t in range(3)) for b in cands[cid])
                        costs, item_bundles = expand_type_alloc(tuple(rows), padded_sa)
                        assert is_efx0(costs, item_bundles)
                        realized_checks += 1
    print(f"[Audit 2 PASS] Independent exact Sutherland-Hodgman polygon audit over all 250 cases "
          f"(area2=1 each, total_cells={total_cells}, concrete integer EFX_0 checks={realized_checks})")


# ==============================================================================
# 3. Audit 3: Constructive Shared-Cheapest Insertion + Cheapest-Bundle Normalization
# ==============================================================================

def cheapest_bundle_normalize(costs, bundles):
    """Zero-loop 3-agent Cheapest-Bundle Normalization returning (bundles', sink)."""
    totals = [[bundle_cost(costs[i], bundles[j]) for j in range(3)] for i in range(3)]
    ks = [min(range(3), key=lambda j: totals[i][j]) for i in range(3)]
    for i in range(3):
        if totals[i][i] == totals[i][ks[i]]:
            return bundles, i
    for a, b in ((0, 1), (0, 2), (1, 2)):
        if ks[a] == b and ks[b] == a:
            c = 3 - a - b
            out = [None, None, None]
            out[a], out[b], out[c] = bundles[b], bundles[a], bundles[c]
            return tuple(out), a
    # Must be a 3-cycle
    out = tuple(bundles[ks[i]] for i in range(3))
    return out, 0


def shared_cheapest_insert(costs, bundles, e_star):
    """Constructive proof of the Shared-Cheapest Insertion Lemma (all nonnegative costs)."""
    # Find two agents sharing e_star as weakly cheapest across all items
    n_items = len(costs[0])
    cheapest_agents = [i for i in range(3) if costs[i][e_star] == min(costs[i])]
    assert len(cheapest_agents) >= 2
    u, v = cheapest_agents[0], cheapest_agents[1]
    w = 3 - u - v
    b, _ = cheapest_bundle_normalize(costs, bundles)
    assert is_efx0(costs, b)
    totals = [[bundle_cost(costs[i], b[j]) for j in range(3)] for i in range(3)]
    for s in (u, v):
        if totals[s][s] == min(totals[s]):
            out = list(b)
            out[s] = b[s] | {e_star}
            return tuple(out)
    # Otherwise w must be a sink
    assert totals[w][w] == min(totals[w])
    trial_w = list(b)
    trial_w[w] = b[w] | {e_star}
    trial_w = tuple(trial_w)
    if is_efx0(costs, trial_w):
        return trial_w
    a = u if totals[w][u] <= totals[w][v] else v
    o = v if a == u else u
    if totals[a][w] == min(totals[a]):
        out = [None, None, None]
        out[a] = trial_w[w]
        out[w] = b[a]
        out[o] = b[o]
        return tuple(out)
    assert totals[a][o] == min(totals[a])
    if totals[o][a] == min(totals[o]):
        out = [None, None, None]
        out[a] = b[o] | {e_star}
        out[o] = b[a]
        out[w] = b[w]
        return tuple(out)
    assert totals[o][w] == min(totals[o])
    out = [None, None, None]
    out[o] = trial_w[w]
    out[a] = b[o]
    out[w] = b[a]
    return tuple(out)


def solve_efx0_bruteforce(costs):
    m = len(costs[0])
    for assign in product(range(3), repeat=m):
        bundles = tuple(frozenset(e for e, a in enumerate(assign) if a == i) for i in range(3))
        if is_efx0(costs, bundles):
            return bundles
    return None


def audit_3_shared_cheapest_insertion():
    rng = Random(20261126)
    tested = 0
    for m in range(1, 8):
        for _ in range(45):
            prev = [[rng.randrange(5) for _ in range(m - 1)] for _ in range(3)]
            u, v = rng.sample(range(3), 2)
            rows = []
            for i in range(3):
                if i in (u, v):
                    e_val = rng.randrange(min(prev[i], default=4) + 1)
                else:
                    e_val = rng.randrange(5)
                rows.append(tuple(prev[i] + [e_val]))
            rows = tuple(rows)
            init = solve_efx0_bruteforce(tuple(tuple(r) for r in prev))
            assert init is not None
            res = shared_cheapest_insert(rows, init, m - 1)
            assert is_efx0(rows, res)
            assert sum(len(b) for b in res) == m
            assert set().union(*res) == set(range(m))
            tested += 1
    print(f"[Audit 3 PASS] Constructive Shared-Cheapest Insertion verified on {tested} instances (zeros & ties included)")


# ==============================================================================
# 4. Audit 4: Theorem 2 — Sharp T = 4 Unbounded-Imbalance Phase Transition
# ==============================================================================

def is_efx0_t4(M, o0, o1, o3, a0, a1, a2):
    cmat = (
        (1, M * M, 1, M),
        (M * M, 1, 1, M),
        (1, M, 1, M * M),
    )
    ac = (a0, a1, a2)
    def bcost(i, j):
        return (
            (cmat[i][0] if o0 == j else 0) +
            (cmat[i][1] if o1 == j else 0) +
            (cmat[i][3] if o3 == j else 0) +
            ac[j]
        )
    for i in range(3):
        own = bcost(i, i)
        owned_costs = []
        if o0 == i:
            owned_costs.append(cmat[i][0])
        if o1 == i:
            owned_costs.append(cmat[i][1])
        if o3 == i:
            owned_costs.append(cmat[i][3])
        if ac[i] > 0:
            owned_costs.append(1)
        if not owned_costs:
            continue
        trim = own - min(owned_costs)
        for j in range(3):
            if j != i and trim > bcost(i, j):
                return False
    return True


def audit_4_theorem2_t4_barrier():
    # Part 1: Constructive witness for M = 1, 2, 15, 20, 50, 100
    for M in (1, 2, 15, 20, 50, 100):
        assert is_efx0_t4(M, 0, 1, 0, 3 * M, 4 * M, 5 * M)
    # Part 2: Exhaustive enumeration over ALL allocations at M = 15 and M = 16
    for M in (15, 16):
        total = 12 * M
        sat_count = 0
        min_spread = 10**9
        for o0, o1, o3 in product(range(3), repeat=3):
            for a0 in range(total + 1):
                for a1 in range(total - a0 + 1):
                    a2 = total - a0 - a1
                    if is_efx0_t4(M, o0, o1, o3, a0, a1, a2):
                        sat_count += 1
                        spread = max(a0, a1, a2) - min(a0, a1, a2)
                        if spread < min_spread:
                            min_spread = spread
        assert sat_count > 0
        assert min_spread >= M - 2, f"Spread {min_spread} < M - 2 at M = {M}"
        print(f"  T=4 exhaustive M={M}: checked {27 * (total + 1) * (total + 2) // 2} allocations, "
              f"sat={sat_count}, min_spread={min_spread} >= {M - 2}")
    print("[Audit 4 PASS] Theorem 2 (T=4 unbounded-imbalance phase transition) verified")


# ==============================================================================
# 5. Audit 5: Theorem 3 — Positive Integral m = 7 Algorithmic Obstructions
# ==============================================================================

PAIRS = (frozenset((0, 1)), frozenset((2, 3)), frozenset((4, 5)))
MINIMUM = (
    (21, 7, 27, 9, 22, 22, 30),
    (12, 20, 14, 6, 1, 18, 27),
    (15, 3, 23, 20, 14, 4, 22),
)
MAXIMUM = (
    (22, 2, 29, 27, 3, 28, 12),
    (12, 16, 8, 25, 29, 1, 1),
    (21, 25, 14, 10, 2, 10, 15),
)
RECUT = (
    (24, 26, 13, 14, 9, 30, 11),
    (25, 22, 9, 2, 11, 5, 11),
    (25, 26, 27, 7, 21, 10, 30),
)


def all_partitions(items, k):
    items = tuple(items)
    for assign in product(range(k), repeat=len(items)):
        yield tuple(frozenset(g for g, a in zip(items, assign) if a == i) for i in range(k))


def own_cost_vec(costs, bundles):
    return tuple(bundle_cost(costs[i], bundles[i]) for i in range(3))


def audit_5_theorem3_obstructions():
    # 5a. Envy-cycle swap breaks EFX_0 at m = 6
    cycle = ((5, 5, 8, 1, 2, 3), (3, 3, 5, 5, 2, 3), (5, 5, 5, 5, 3, 3))
    swapped = (PAIRS[1], PAIRS[0], PAIRS[2])
    assert is_efx0(cycle, PAIRS)
    assert own_cost_vec(cycle, PAIRS) == (10, 10, 6)
    assert own_cost_vec(cycle, swapped) == (9, 6, 6)
    assert not is_efx0(cycle, swapped)

    # 5b. Triple identical cheapest-chore padding fails at m = 9
    fav = ((5, 5, 3, 3, 3, 3, 1, 1, 1),) * 3
    assert is_efx0(fav, PAIRS)
    assert not is_efx0(fav, tuple(b | {6 + i} for i, b in enumerate(PAIRS)))

    # 5c. MINIMUM and MAXIMUM exhaustive m = 7 cost-Pareto obstructions
    full_7 = list(all_partitions(range(7), 3))
    partial_6 = [a for e in range(7) for a in all_partitions([g for g in range(7) if g != e], 3)]
    assert len(full_7) == 2187 and len(partial_6) == 5103
    for name, costs, sign in (("MINIMUM", MINIMUM, -1), ("MAXIMUM", MAXIMUM, 1)):
        assert all(x > 0 for row in costs for x in row)
        assert is_efx0(costs, PAIRS)
        init_vec = own_cost_vec(costs, PAIRS)
        # Check PAIRS has no single-item insertion
        for i in range(3):
            trial = PAIRS[:i] + (PAIRS[i] | {6},) + PAIRS[i + 1:]
            assert not is_efx0(costs, trial)
        # Check PAIRS is Pareto-extremal among all 6-chore strong EFX_0 allocations
        for alloc in partial_6:
            vec = own_cost_vec(costs, alloc)
            if vec != init_vec and all(sign * (n - o) >= 0 for n, o in zip(vec, init_vec)):
                assert not is_efx0(costs, alloc), f"{name} dominated on 6 chores"
        # Check NO complete 7-chore strong EFX_0 allocation dominates PAIRS in this direction
        sat_7 = [a for a in full_7 if is_efx0(costs, a)]
        assert len(sat_7) > 0
        for alloc in sat_7:
            vec = own_cost_vec(costs, alloc)
            assert not all(sign * (n - o) >= 0 for n, o in zip(vec, init_vec))

    # 5d. RECUT exhaustive check: no envy cycles, no insertion, no 2-agent recut, no sink release
    assert all(x > 0 for row in RECUT for x in row)
    assert is_efx0(RECUT, PAIRS)
    mat = [[bundle_cost(RECUT[i], PAIRS[j]) for j in range(3)] for i in range(3)]
    for length in (2, 3):
        for cyc in permutations(range(3), length):
            assert not all(mat[i][j] < mat[i][i] for i, j in zip(cyc, cyc[1:] + cyc[:1]))
    for i in range(3):
        assert not is_efx0(RECUT, PAIRS[:i] + (PAIRS[i] | {6},) + PAIRS[i + 1:])
    for i, j in combinations(range(3), 2):
        pool = sorted(PAIRS[i] | PAIRS[j] | {6})
        for left, right in all_partitions(pool, 2):
            trial = list(PAIRS)
            trial[i], trial[j] = left, right
            assert not is_efx0(RECUT, tuple(trial))
    sink_agents = [i for i in range(3) if mat[i][i] == min(mat[i])]
    assert len(sink_agents) > 0
    for i in sink_agents:
        for g in PAIRS[i]:
            if RECUT[i][6] < RECUT[i][g]:
                trial = PAIRS[:i] + ((PAIRS[i] - {g}) | {6},) + PAIRS[i + 1:]
                assert not is_efx0(RECUT, trial)
    assert is_efx0(RECUT, (frozenset((0, 2)), frozenset((3, 4, 5)), frozenset((1, 6))))
    print("[Audit 5 PASS] Theorem 3 (MINIMUM, MAXIMUM, RECUT, cycle, triple-padding) exhaustively verified")


# ==============================================================================
# 6. Audit 6: Zero-Float AST Self-Check
# ==============================================================================

def audit_6_zero_float_self_check():
    src = Path(__file__).read_text()
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found: {node.value}")
        if isinstance(node, ast.Div):
            raise AssertionError("True-division operator (ast.Div) found")
    print("[Audit 6 PASS] AST self-audit confirmed ZERO float literals and ZERO ast.Div operators")


def main():
    t0 = monotonic_ns()
    here = Path(__file__).resolve().parent
    cert_path = here.joinpath("lean", "ThreeTypeChoresEFX", "CertData.lean")
    data = audit_1_farkas_certs(cert_path)
    audit_2_sutherland_hodgman(data)
    audit_3_shared_cheapest_insertion()
    audit_4_theorem2_t4_barrier()
    audit_5_theorem3_obstructions()
    audit_6_zero_float_self_check()
    elapsed_ms = (monotonic_ns() - t0) // 1_000_000
    print(f"\nALL 6 EXACT ZERO-FLOAT AUDITS PASSED ({elapsed_ms} ms).")


if __name__ == "__main__":
    main()
