"""Hermetic exact computations for the even-order deeply critical cliques.

Every computed number in the manuscript is produced here.  The script reads
no manuscript file.  It rebuilds the dicyclic group Dic_{2k+1} and the
Cayley digraphs G_k, checks that the index encoding used by the Lean library
is the Cayley digraph and that the 12-vertex graph dc12 is G_1, and re-checks
every step of the written proof: the orientation, the out-degree and arc
count, the two-dipath covering behind the absolute-clique lemma, and the
nine conditions of the deletion witness for every arc.  For each arc it also
checks directly that the merged colouring is an oriented (n - 2)-colouring
of G_k - ab.  For dc12 it confirms by exhaustive search that no oriented
colouring with fewer colours exists, before and after any arc deletion.  Its
only input is the trust ledger, from which it reads the claim counts quoted
in the abstract.
"""

# Standard Library
import contextlib
import io
import itertools
import json
from pathlib import Path

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent
K_GRAPH = 8  # input_param: G_k is built and audited for 1 <= k <= K_GRAPH
K_GROUP = 3  # input_param: group axioms are checked on all triples, k <= K_GROUP
K_LITERAL = 3  # input_param: the literal colouring definition is used, k <= K_LITERAL

# --- witness box (printed verbatim in Section 1, followed by witness_box()) begin ---
def dc12():  # u_i = i, v_i = 6 + i (i in Z_6)
    A = set()
    for i in range(6):
        A |= {(i, (i + 1) % 6), (i, 6 + i),
              (6 + i, (i + 3) % 6),
              (6 + (i + 1) % 6, 6 + i)}
    return A
def reach(A, x, y):  # x->y or 2-path x->z->y
    return (x, y) in A or any(
        (x, z) in A and (z, y) in A
        for z in range(12))
def witness_box():
    A = dc12()
    ok = all(reach(A, x, y) or reach(A, y, x)
             for x in range(12)
             for y in range(x + 1, 12))
    print(len(A), ok)
# --- witness box end ---


class Dic:
    """The dicyclic group Dic_{2k+1} of order 8k + 4.

    An element (e, i) stands for r^i s^e with i in Z_M, M = 4k + 2, and
    m = 2k + 1, so that r^M = 1, s^2 = r^m and s r = r^{-1} s.
    """

    def __init__(self, k):
        self.k, self.M, self.m = k, 4 * k + 2, 2 * k + 1
        self.n = 2 * self.M
        self.elems = [(e, i) for e in (0, 1) for i in range(self.M)]
        self.one = (0, 0)

    def __call__(self, a, b):
        (ea, i), (eb, j), M = a, b, self.M
        if ea == 0:
            return (eb, (i + j) % M)
        if eb == 0:
            return (1, (i - j) % M)
        return (0, (i - j + self.m) % M)

    def inv(self, a):
        return next(b for b in self.elems if self(a, b) == self.one)

    def index(self, a):  # Lean vertex index: r^i -> i, r^i s -> M + i
        return a[0] * self.M + a[1]

    def gens(self):  # the connection set S = {r, ..., r^k, s}
        return [(0, t) for t in range(1, self.k + 1)] + [(1, 0)]


def cayley(g):
    """Arc set of G_k on Lean indices: u -> v iff u^{-1} v lies in S."""
    S = set(g.gens())
    return {(g.index(u), g.index(v)) for u in g.elems for v in g.elems
            if g(g.inv(u), v) in S}


def lean_dic_clique(k):
    """Python transcription of the Lean definition `dicClique k`."""
    M, m, n = 4 * k + 2, 2 * k + 1, 8 * k + 4
    ts = range(1, k + 1)
    A = set()
    for x, y in itertools.product(range(n), repeat=2):
        if ((x < M and y < M and any(y == (x + t) % M for t in ts))
                or (x < M and y == x + M)
                or (M <= x and y < M and y == (x + m) % M)
                or (M <= x and M <= y
                    and any(x % M == (y + t) % M for t in ts))):
            A.add((x, y))
    return A


def lean_dc12():
    """Python transcription of the Lean definition `dc12`."""
    A = set()
    for x, y in itertools.product(range(12), repeat=2):
        if ((x < 6 and y < 6 and y == (x + 1) % 6)
                or (x < 6 and y == x + 6)
                or (6 <= x and y < 6 and y == (x + 3) % 6)
                or (6 <= x and 6 <= y and x % 6 == (y + 1) % 6)):
            A.add((x, y))
    return A


def is_oriented(A, n):
    return (all((x, x) not in A for x in range(n))
            and all((y, x) not in A for x, y in A))


def colouring_ok_literal(A, phi):
    """The Lean definition IsOrientedColoring, clause by clause."""
    if any(phi[x] == phi[y] for x, y in A):
        return False
    return all(phi[y] != phi[u] for (x, y), (u, v)
               in itertools.product(A, repeat=2) if phi[x] == phi[v])


def colouring_ok(A, phi):
    """Equivalent fast form: colour pairs of arcs are loop-free and
    antisymmetric.  Clause (ii) fails for arcs xy, uv exactly when
    (phi x, phi y) and (phi u, phi v) are opposite pairs."""
    P = {(phi[x], phi[y]) for x, y in A}
    return all(c != d and (d, c) not in P for c, d in P)


def two_dipath_cover(A, n):
    """Counts of unordered pairs that are adjacent or joined by a 2-dipath."""
    out = {v: {y for x, y in A if x == v} for v in range(n)}
    adj = dipath = missing = 0
    for x, y in itertools.combinations(range(n), 2):
        if (x, y) in A or (y, x) in A:
            adj += 1
        elif out[x] & {z for z in range(n) if y in out[z]} or \
                out[y] & {z for z in range(n) if x in out[z]}:
            dipath += 1
        else:
            missing += 1
    return adj, dipath, missing


def witness_at_one(g, h):
    """Witness pair (x, y) for the arc 1 -> h of G_k (h in S)."""
    if h[0] == 0:  # h = r^t
        return (1, h[1]), (1, g.m)
    return (1, g.M - 1), (0, g.M - 1)  # h = s


def witness_conditions(A, n, a, b, x, y):
    """The nine conditions of the deletion-witness lemma, in order."""
    def arc(u, v):
        return (u, v) in A

    def adj(u, v):
        return arc(u, v) or arc(v, u)

    V = range(n)
    return [
        arc(b, x),
        not adj(a, x),
        all(c == b for c in V if arc(a, c) and arc(c, x)),
        not any(arc(x, c) and arc(c, a) for c in V),
        arc(y, a),
        not adj(y, b),
        all(c == a for c in V if arc(y, c) and arc(c, b)),
        not any(arc(b, c) and arc(c, y) for c in V),
        not arc(x, y),
    ]


def merged_colouring(n, a, b, x, y):
    """Colour classes {a, x}, {b, y} and singletons, numbered 0..n-3."""
    rest = [v for v in range(n) if v not in (a, b, x, y)]
    phi = {a: 0, x: 0, b: 1, y: 1}
    phi.update({v: 2 + j for j, v in enumerate(rest)})
    return phi


def dc12_family_witness(arc):
    """The witness of Section 4 for an arc u -> u h of G_1, translated."""
    g = Dic(1)
    elem = {g.index(z): z for z in g.elems}
    u, v = elem[arc[0]], elem[arc[1]]
    h = g(g.inv(u), v)
    x0, y0 = witness_at_one(g, h)
    return arc, (g.index(g(u, x0)), g.index(g(u, y0)))


def audit_group(e):
    ok = True
    for k in range(1, K_GROUP + 1):
        g = Dic(k)
        r, s = (0, 1), (1, 0)
        for a, b, c in itertools.product(g.elems, repeat=3):
            ok &= g(g(a, b), c) == g(a, g(b, c))
        for a in g.elems:
            ok &= g(g.one, a) == a == g(a, g.one)
            ok &= g(a, g.inv(a)) == g.one
        ok &= g(s, s) == (0, g.m) and g(g(s, r), g.inv(s)) == g.inv(r)
    for k in range(1, K_GRAPH + 1):
        g = Dic(k)
        assert len({g(a, b) for a in g.elems for b in g.elems}) == g.n
    e.check('dicyclic_group_axioms', ok, f'k <= {K_GROUP}')
    # Exact 2x2 matrix faithful representation over Z[x]/(x^m + 1), where x
    # represents a primitive M-th root of unity (x^m = -1, x^M = 1, x^{-1} = -x^{m-1}).
    mat_ok = True
    for k in range(1, K_GRAPH + 1):
        g = Dic(k)
        m, M = g.m, g.M

        def poly_mul(p, q):
            res = [0] * m
            for i, a in enumerate(p):
                if not a:
                    continue
                for j, b in enumerate(q):
                    if not b:
                        continue
                    s = i + j
                    if s < m:
                        res[s] += a * b
                    else:
                        res[s - m] -= a * b
            return tuple(res)

        def poly_add(p, q):
            return tuple(a + b for a, b in zip(p, q))

        def poly_neg(p):
            return tuple(-a for a in p)

        def mat_mul(A, B):
            return (
                (poly_add(poly_mul(A[0][0], B[0][0]), poly_mul(A[0][1], B[1][0])),
                 poly_add(poly_mul(A[0][0], B[0][1]), poly_mul(A[0][1], B[1][1]))),
                (poly_add(poly_mul(A[1][0], B[0][0]), poly_mul(A[1][1], B[1][0])),
                 poly_add(poly_mul(A[1][0], B[0][1]), poly_mul(A[1][1], B[1][1]))),
            )

        zero = (0,) * m
        one = (1,) + (0,) * (m - 1)
        neg_one = (-1,) + (0,) * (m - 1)
        zeta = (0, 1) + (0,) * (m - 2)
        zeta_inv = (0,) * (m - 1) + (-1,)
        R_mat = ((zeta, zero), (zero, zeta_inv))
        S_mat = ((zero, one), (neg_one, zero))
        I_mat = ((one, zero), (zero, one))
        # Powers R^i for i = 0..M-1
        R_pows = [I_mat]
        for _ in range(M - 1):
            R_pows.append(mat_mul(R_pows[-1], R_mat))
        mat_ok &= mat_mul(R_pows[-1], R_mat) == I_mat
        mat_ok &= mat_mul(S_mat, S_mat) == R_pows[m]
        mat_ok &= mat_mul(S_mat, R_mat) == mat_mul(R_pows[M - 1], S_mat)
        imgs = {}
        for e_bit, i in g.elems:
            imgs[(e_bit, i)] = R_pows[i] if e_bit == 0 else mat_mul(R_pows[i], S_mat)
        mat_ok &= len(set(imgs.values())) == g.n
        if k <= K_GROUP:
            for a in g.elems:
                for b in g.elems:
                    mat_ok &= mat_mul(imgs[a], imgs[b]) == imgs[g(a, b)]
    e.check('dicyclic_matrix_normal_form', mat_ok, f'faithful 2x2 rep k <= {K_GRAPH}')
    e.emit('group_k_max', K_GROUP, note='input_param: largest k with all triples checked')


def audit_family(e):
    rows, total_arcs, total_witness = [], 0, 0
    lit_arcs, orders = 0, []
    for k in range(1, K_GRAPH + 1):
        g = Dic(k)
        n = g.n
        orders.append(n)
        A = cayley(g)
        e.check(f'lean_encoding_k{k}', A == lean_dic_clique(k),
                'dicClique k equals the Cayley digraph on Lean indices')
        S = g.gens()
        e.check(f'connection_set_k{k}',
                not set(S) & {g.inv(h) for h in S} and g.one not in S,
                'S is disjoint from its inverses and avoids 1')
        e.check(f'oriented_k{k}', is_oriented(A, n), f'n={n}')
        deg = {len([1 for x, y in A if x == v]) for v in range(n)}
        e.check(f'outdeg_k{k}', deg == {k + 1}, str(deg))
        e.check(f'arc_count_k{k}', len(A) == n * (k + 1), str(len(A)))
        adj, dip, miss = two_dipath_cover(A, n)
        e.check(f'two_dipath_cover_k{k}', miss == 0,
                f'{adj} adjacent, {dip} by a 2-dipath')
        bad = 0
        for u in g.elems:
            for h in S:
                x0, y0 = witness_at_one(g, h)
                a, b = g.index(u), g.index(g(u, h))
                x, y = g.index(g(u, x0)), g.index(g(u, y0))
                conds = witness_conditions(A, n, a, b, x, y)
                Aab = A - {(a, b)}
                phi = merged_colouring(n, a, b, x, y)
                good = (all(conds) and len({a, b, x, y}) == 4
                        and max(phi.values()) == n - 3
                        and colouring_ok(Aab, phi))
                if k <= K_LITERAL:
                    good &= colouring_ok_literal(Aab, phi)
                    lit_arcs += 1
                bad += not good
                total_witness += 1
        e.check(f'deletion_witnesses_k{k}', bad == 0,
                f'{len(A)} arcs, {bad} failures')
        total_arcs += len(A)
        if k <= 4:
            rows.append(f'{k} & {n} & {k + 1} & {len(A)} & {adj} & {dip} \\\\')
    e.check('witness_total', total_witness == total_arcs, str(total_arcs))
    e.check('dc12_orbit_witnesses_are_family',
            [((a, b), (x, y)) for (a, b), (x, y) in DC12_ORBIT_WITNESSES]
            == [dc12_family_witness(arc) for arc, _ in DC12_ORBIT_WITNESSES],
            'Table 1 is the translated identity witness of Section 4')
    e.emit('k_max', K_GRAPH, note='input_param: largest k with G_k audited')
    e.emit('n_max', max(orders), note='order of G_{k_max}')
    e.emit('arcs_checked', total_arcs, note='arcs with a checked witness')
    e.emit('literal_k_max', K_LITERAL,
           note='input_param: largest k checked with the literal colouring definition')
    e.emit('literal_arcs', lit_arcs,
           note='deletions checked with the literal definition')
    e.emit_table('family_rows', '\n'.join(rows))


def least_colouring(A, n, cap):
    """Least number of colours of an oriented colouring, searched up to cap
    colours by backtracking with canonical colour order; None if > cap."""
    def extend(phi, v, used, limit):
        if v == n:
            return True
        for c in range(min(used + 1, limit)):
            phi[v] = c
            if partial_ok(phi, v) and extend(phi, v + 1, max(used, c + 1),
                                            limit):
                return True
        del phi[v]
        return False

    def partial_ok(phi, v):
        P = set()
        for x, y in A:
            if x in phi and y in phi and x <= v and y <= v:
                P.add((phi[x], phi[y]))
        return all(c != d and (d, c) not in P for c, d in P)

    for limit in range(1, cap + 1):
        if extend({}, 0, 0, limit):
            return limit
    return None


def audit_dc12(e):
    g = Dic(1)
    A = lean_dc12()
    e.check('dc12_equals_G1', A == cayley(g) == lean_dic_clique(1),
            'dc12 = G_1 on the same vertex numbering')
    e.check('dc12_matches_box', A == dc12(), 'witness box builds dc12')
    adj, dip, miss = two_dipath_cover(A, 12)
    e.emit('dc_order', len({v for arc in A for v in arc}),
           note='order of dc12')
    e.emit('dc_arcs', len(A), note='arcs of dc12')
    e.emit('dc_pairs', adj + dip + miss, note='unordered pairs of dc12')
    e.emit('dc_adj_pairs', adj, note='adjacent pairs of dc12')
    e.emit('dc_dipath_pairs', dip, note='non-adjacent pairs of dc12')
    e.check('dc12_chi', least_colouring(A, 12, 12) == 12,
            'no oriented colouring of dc12 with 11 colours')
    drops = set()
    for a, b in sorted(A):
        drops.add(least_colouring(A - {(a, b)}, 12, 12))
    e.check('dc12_chi_minus_arc', drops == {10}, str(drops))
    e.emit('dc_chi_drop', min(drops),
           note='chi_o(dc12 - ab) for every arc ab')
    audit_dc12_orbits(e, A)


def label(v):
    """TeX name of a dc12 vertex: u_i = i and v_i = 6 + i."""
    return f'u_{v}' if v < 6 else f'v_{v - 6}'


# Orbit representatives of the arcs of dc12 under the rotation, each with
# the witness pair (x, y) of Lemma 10 used in the proof of Theorem 1.
DC12_ORBIT_WITNESSES = [
    ((0, 1), (7, 9)),  # u_0 -> u_1 with (v_1, v_3)
    ((0, 6), (11, 5)),  # u_0 -> v_0 with (v_5, u_5)
    ((6, 3), (4, 7)),  # v_0 -> u_3 with (u_4, v_1)
    ((7, 6), (3, 1)),  # v_1 -> v_0 with (u_3, u_1)
]


def audit_dc12_orbits(e, A):
    """The hand proof of Theorem 1: rotation, coverage, orbit witnesses."""
    def rot(v):
        return (v + 1) % 6 if v < 6 else 6 + (v - 5) % 6

    e.check('dc12_rotation_automorphism',
            {(rot(x), rot(y)) for x, y in A} == A, 'i -> i + 1 on u and v')
    orbits = set()
    for arc in A:
        orb, cur = set(), arc
        while cur not in orb:
            orb.add(cur)
            cur = (rot(cur[0]), rot(cur[1]))
        orbits.add(frozenset(orb))
    e.check('dc12_orbit_sizes', {len(o) for o in orbits} == {6},
            str(sorted(len(o) for o in orbits)))
    reps = [arc for arc, _ in DC12_ORBIT_WITNESSES]
    hit = {o for o in orbits for r in reps if r in o}
    e.check('dc12_orbit_reps', len(reps) == len(hit) == len(orbits),
            'one representative per orbit')
    e.emit('dc_orbits', len(orbits), note='arc orbits of dc12 under rotation')

    def nout(v):
        return {y for x, y in A if x == v}

    def nin(v):
        return {x for x, y in A if y == v}

    for root in (0, 6):
        near = nout(root) | nin(root)
        for z in nout(root):
            near |= nout(z)
        for z in nin(root):
            near |= nin(z)
        e.check(f'dc12_cover_from_{label(root)}',
                near - {root} == set(range(12)) - {root},
                f'{len(near - {root})} vertices reached')
    e.emit('dc_others', len(near - {root}),
           note='vertices of dc12 other than a fixed one')
    rows = []
    for (a, b), (x, y) in DC12_ORBIT_WITNESSES:
        conds = witness_conditions(A, 12, a, b, x, y)
        e.check(f'dc12_witness_{label(a)}_{label(b)}', all(conds),
                str(conds))
        s3, s4 = nout(a) & nin(x), nout(x) & nin(a)
        s7, s8 = nout(y) & nin(b), nout(b) & nin(y)
        e.check(f'dc12_witness_sets_{label(a)}_{label(b)}',
                s3 == {b} and s7 == {a} and not s4 and not s8,
                f'{s3} {s4} {s7} {s8}')
        rows.append(f'${label(a)}\\to {label(b)}$ & ${label(x)}$ & '
                    f'${label(y)}$ & $\\{{{label(b)}\\}}$ & '
                    f'$\\{{{label(a)}\\}}$ \\\\')
    e.emit_table('dc_witness_rows', '\n'.join(rows))


def run_witness(e):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        witness_box()
    e.check('witness_box_output', out.getvalue() == '24 True\n',
            out.getvalue().strip())


def claim_share(e):
    """Claim-share totals read from the trust ledger (an allowed input)."""
    tb = json.loads(HERE.joinpath('trust-boundary.json').read_text())
    claims = tb.get('claims', [])
    lean = [c for c in claims if c.get('tier') == 'lean_kernel']
    main = [c for c in claims if c.get('in_main')]
    abstract_lean = [c for c in lean if c.get('in_abstract')]
    supp_lemmas = [c for c in lean if not c.get('in_abstract')]
    e.emit('main_claims', len(main), note='main results')
    e.emit('main_lean', sum(1 for c in main if c.get('tier') == 'lean_kernel'),
           note='main results checked by Lean')
    e.emit('all_claims', sum(1 for c in claims if c.get('tier') != 'open'),
           note='all tracked results')
    e.emit('lean_claims', len(lean), note='tracked results checked by Lean')
    e.emit('compared_claims', len(abstract_lean),
           note='abstract/main Lean results exposed for comparison')
    e.emit('supporting_lemmas_lean', len(supp_lemmas),
           note='supporting lemmas checked by Lean')
    e.emit('written_claims',
           sum(1 for c in claims if c.get('tier') == 'written'),
           note='results proved by hand only')


def audit_order_four(e):
    """Exhaustive check: no oriented graph on four labelled vertices is a
    deeply critical oriented clique."""
    n = 4
    pairs = list(itertools.combinations(range(n), 2))
    graphs = found = 0
    for choice in itertools.product(range(3), repeat=len(pairs)):
        A = {(a, b) if c == 1 else (b, a)
             for (a, b), c in zip(pairs, choice) if c}
        graphs += 1
        if least_colouring(A, n, n) != n:
            continue
        if all(least_colouring(A - {ab}, n, n) == n - 2 for ab in A):
            found += 1
    e.check('order_four_none', found == 0, f'{found} of {graphs}')
    e.emit('four_order', n, note='order of the exhaustive small check')
    e.emit('four_graphs', graphs,
           note='oriented graphs on four labelled vertices checked')


def _rot12_orbit_masks():
    """Precompute 12-bit out/in adjacency masks for the 10 rho-arc orbits."""
    def make_pair(arcs):
        out = [0] * 12
        inn = [0] * 12
        for a, b in arcs:
            out[a] |= 1 << b
            inn[b] |= 1 << a
        return tuple(out), tuple(inn)

    zero = ((0,) * 12, (0,) * 12)
    u1 = [zero,
          make_pair([(i, (i + 1) % 6) for i in range(6)]),
          make_pair([((i + 1) % 6, i) for i in range(6)])]
    u2 = [zero,
          make_pair([(i, (i + 2) % 6) for i in range(6)]),
          make_pair([((i + 2) % 6, i) for i in range(6)])]
    v1 = [zero,
          make_pair([(6 + i, 6 + (i + 1) % 6) for i in range(6)]),
          make_pair([(6 + (i + 1) % 6, 6 + i) for i in range(6)])]
    v2 = [zero,
          make_pair([(6 + i, 6 + (i + 2) % 6) for i in range(6)]),
          make_pair([(6 + (i + 2) % 6, 6 + i) for i in range(6)])]
    cross = []
    for d in range(6):
        cross.append([
            zero,
            make_pair([(i, 6 + (i + d) % 6) for i in range(6)]),
            make_pair([(6 + (i + d) % 6, i) for i in range(6)]),
        ])
    return u1, u2, v1, v2, cross


def _reach_mask(out, inn, s):
    reach = (1 << s) | out[s] | inn[s]
    m = out[s]
    while m:
        lsb = m & -m
        reach |= out[lsb.bit_length() - 1]
        m ^= lsb
    m = inn[s]
    while m:
        lsb = m & -m
        reach |= inn[lsb.bit_length() - 1]
        m ^= lsb
    return reach


def _masks_colouring_ok(out, phi):
    pairs = set()
    for u in range(12):
        cu = phi[u]
        m = out[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            cv = phi[v]
            if cu == cv or (cv, cu) in pairs:
                return False
            pairs.add((cu, cv))
            m ^= lsb
    return True


def _rot12_can_10_colour_deleted(out, inn, a, b):
    """Exact check of chi_o(G - ab) <= 10 for an absolute clique G of order 12.

    Deleting ab can break incompatibility only for pairs touching {a, b}.
    Since every refinement of an oriented colouring is oriented, an oriented
    10-colouring exists iff either two disjoint compatible pairs {a, x}, {b, y}
    or a compatible triple {a, b, w} merges into a valid 10-colouring.
    """
    out2 = list(out)
    inn2 = list(inn)
    out2[a] &= ~(1 << b)
    inn2[b] &= ~(1 << a)
    all_v = 4095
    ca = all_v & ~_reach_mask(out2, inn2, a)
    cb = all_v & ~_reach_mask(out2, inn2, b)
    if not ca and not cb:
        return False
    # Case 1: two disjoint pairs {a, x} and {b, y} (x != b, y != a, x != y)
    xa = ca & ~(1 << b)
    yb = cb & ~(1 << a)
    if xa and yb:
        mx = xa
        while mx:
            lx = mx & -mx
            x = lx.bit_length() - 1
            my = yb & ~lx
            while my:
                ly = my & -my
                y = ly.bit_length() - 1
                phi = list(range(12))
                phi[x] = a
                phi[y] = b
                if _masks_colouring_ok(out2, phi):
                    return True
                my ^= ly
            mx ^= lx
    # Case 2: single 3-class {a, b, w}
    if ca & (1 << b):
        mw = ca & cb
        while mw:
            lw = mw & -mw
            w = lw.bit_length() - 1
            phi = list(range(12))
            phi[b] = a
            phi[w] = a
            if _masks_colouring_ok(out2, phi):
                return True
            mw ^= lw
    return False


def _is_iso_dc12(out, dc_out):
    if [m.bit_count() for m in out] != [2] * 12:
        return False
    p = [-1] * 12
    used = [False] * 12

    def bt(v):
        if v == 12:
            return True
        imgs = (0,) if v == 0 else range(12)
        for img in imgs:
            if used[img]:
                continue
            ok = True
            for u in range(v):
                pu = p[u]
                if (bool(out[u] & (1 << v)) != bool(dc_out[pu] & (1 << img))
                        or bool(out[v] & (1 << u)) != bool(dc_out[img] & (1 << pu))):
                    ok = False
                    break
            if not ok:
                continue
            p[v] = img
            used[img] = True
            if bt(v + 1):
                return True
            used[img] = False
            p[v] = -1
        return False

    return bt(0)


def audit_rot12_uniqueness(e):
    """Exhaustive classification of all 3^10 = 59,049 oriented graphs on 12
    labelled vertices invariant under simultaneous 6-cycle rotation rho."""
    u1_t, u2_t, v1_t, v2_t, cr_t = _rot12_orbit_masks()
    # Precompute layer combinations (9 x 9 = 81) and cross combinations (3^6 = 729)
    layer_pairs = []
    for a1, a2, b1, b2 in itertools.product((0, 1, 2), repeat=4):
        lo = [u1_t[a1][0][i] | u2_t[a2][0][i] | v1_t[b1][0][i] | v2_t[b2][0][i]
              for i in range(12)]
        li = [u1_t[a1][1][i] | u2_t[a2][1][i] | v1_t[b1][1][i] | v2_t[b2][1][i]
              for i in range(12)]
        layer_pairs.append((lo, li))
    cross_pairs = []
    for c0, c1, c2, c3, c4, c5 in itertools.product((0, 1, 2), repeat=6):
        co = [cr_t[0][c0][0][i] | cr_t[1][c1][0][i] | cr_t[2][c2][0][i]
              | cr_t[3][c3][0][i] | cr_t[4][c4][0][i] | cr_t[5][c5][0][i]
              for i in range(12)]
        ci = [cr_t[0][c0][1][i] | cr_t[1][c1][1][i] | cr_t[2][c2][1][i]
              | cr_t[3][c3][1][i] | cr_t[4][c4][1][i] | cr_t[5][c5][1][i]
              for i in range(12)]
        cross_pairs.append((co, ci))

    dc_arcs = lean_dc12()
    dc_out = [0] * 12
    for x, y in dc_arcs:
        dc_out[x] |= 1 << y

    total = abs_cliques = 0
    winners = []
    all_v = 4095
    for lo, li in layer_pairs:
        for co, ci in cross_pairs:
            total += 1
            out = [lo[i] | co[i] for i in range(12)]
            inn = [li[i] | ci[i] for i in range(12)]
            if _reach_mask(out, inn, 0) != all_v or _reach_mask(out, inn, 6) != all_v:
                continue
            abs_cliques += 1
            ok = True
            for a in (0, 6):
                m = out[a]
                while m:
                    lsb = m & -m
                    b = lsb.bit_length() - 1
                    if not _rot12_can_10_colour_deleted(out, inn, a, b):
                        ok = False
                        break
                    m ^= lsb
                if not ok:
                    break
            if ok:
                winners.append(out)

    # Independently confirm every winner via exact backtracking & isomorphism to D_12
    all_iso = True
    all_exact_chi = True
    for out in winners:
        all_iso &= _is_iso_dc12(out, dc_out)
        A = {(u, v) for u in range(12) for v in range(12) if out[u] & (1 << v)}
        all_exact_chi &= least_colouring(A, 12, 12) == 12
        for a in (0, 6):
            for b in range(12):
                if (a, b) in A:
                    all_exact_chi &= least_colouring(A - {(a, b)}, 12, 12) == 10

    e.check('rot12_total_checked', total == 3 ** 10, str(total))
    e.check('rot12_all_winners_iso_dc12', len(winners) == 12 and all_iso and all_exact_chi,
            f'{len(winners)} winners, iso={all_iso}, exact_chi={all_exact_chi}')
    e.emit('rot12_graphs', total,
           note='simultaneous-rotation-invariant oriented graphs on 12 vertices')
    e.emit('rot12_abs_cliques', abs_cliques,
           note='rho-invariant absolute oriented cliques of order 12')
    e.emit('rot12_dc_count', len(winners),
           note='rho-invariant deeply critical oriented cliques of order 12 (all isomorphic to D_12)')


def main():
    e = Emitter()
    claim_share(e)
    run_witness(e)
    audit_group(e)
    audit_family(e)
    audit_dc12(e)
    audit_order_four(e)
    audit_rot12_uniqueness(e)
    e.save()
    print(f'compute.py: all {len(e.checks)} checks passed')


if __name__ == '__main__':
    main()
