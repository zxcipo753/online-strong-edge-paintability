#!/usr/bin/env python3
"""Finite checks for Online strong edge coloring of graphs. Uses Python 3.8+."""

import itertools
import json
import math
import random
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

SEED = 26121003
# int.bit_count first appeared in Python 3.10.
pop = getattr(int, "bit_count", lambda mask: format(mask, "b").count("1"))


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def mask_of(items):
    result = 0
    for x in items:
        result |= 1 << x
    return result


class Graph:
    def __init__(self, n, edges):
        self.n = n
        self.edges = sorted({tuple(sorted(pair)) for pair in edges})
        self.index = {pair: i for i, pair in enumerate(self.edges)}
        self.m = len(self.edges)
        self.all = (1 << self.m) - 1
        self.adj = [0] * n
        self.inc = [0] * n
        for i, (u, v) in enumerate(self.edges):
            assert 0 <= u < v < n
            self.adj[u] |= 1 << v
            self.adj[v] |= 1 << u
            self.inc[u] |= 1 << i
            self.inc[v] |= 1 << i
        self.closed = []
        for u, v in self.edges:
            block = 0
            for x in bits(self.adj[u] | self.adj[v]):
                block |= self.inc[x]
            self.closed.append(block)
        self.delta = max(map(pop, self.adj))

    def eid(self, u, v):
        return self.index[tuple(sorted((u, v)))]

    def independent(self, selected):
        return all((self.closed[i] & selected) == 1 << i for i in bits(selected))

    def check_square(self):
        line = [self.inc[u] | self.inc[v] for u, v in self.edges]
        for i, step in enumerate(line):
            square = step
            for f in bits(step):
                square |= line[f]
            assert square == self.closed[i]


def cycle(n):
    return Graph(n, ((i, (i + 1) % n) for i in range(n)))


def circ(n, steps):
    return Graph(n, ((i, (i + h) % n) for i in range(n) for h in steps))


def complete(n):
    return Graph(n, itertools.combinations(range(n), 2))


def biclique(a, b):
    return Graph(a + b, ((u, a + v) for u in range(a) for v in range(b)))


def prism(s):
    return Graph(
        2 * s,
        [(i, s + i) for i in range(s)]
        + [
            (a + i, a + j)
            for a in (0, s)
            for i, j in itertools.combinations(range(s), 2)
        ],
    )


def petersen():
    pairs = list(itertools.combinations(range(5), 2))
    return Graph(
        10,
        (
            (i, j)
            for i, j in itertools.combinations(range(10), 2)
            if set(pairs[i]).isdisjoint(pairs[j])
        ),
    )


def expand(g, sizes):
    bags, start = [], 0
    for size in sizes:
        bags.append(range(start, start + size))
        start += size
    return Graph(start, ((a, b) for u, v in g.edges for a in bags[u] for b in bags[v]))


def blow(g, k):
    return expand(g, [k] * g.n)


def plane(q):
    points = [(1, i, j) for i, j in itertools.product(range(q), repeat=2)]
    points += [(0, 1, i) for i in range(q)] + [(0, 0, 1)]
    n = len(points)
    g = Graph(
        2 * n,
        (
            (i, n + j)
            for i, x in enumerate(points)
            for j, y in enumerate(points)
            if sum(a * b for a, b in zip(x, y)) % q == 0
        ),
    )
    assert all(pop(nbr) == q + 1 for nbr in g.adj)
    assert all(
        pop(g.adj[i] & g.adj[j]) == 1 for i, j in itertools.combinations(range(n), 2)
    )
    return g


def regular(n, d, rng):
    if n % 2 or d >= n:
        raise ValueError("use even n and d<n")
    g = circ(n, list(range(1, d // 2 + 1)) + ([n // 2] if d % 2 else []))
    edge_set = set(g.edges)
    for _ in range(18 * n * d):
        e, f = rng.sample(sorted(edge_set), 2)
        a, b = e
        c, h = f
        if rng.randrange(2):
            c, h = h, c
        new = {tuple(sorted((a, c))), tuple(sorted((b, h)))}
        if len({a, b, c, h}) == 4 and new.isdisjoint(edge_set):
            edge_set.difference_update([e, f])
            edge_set.update(new)
    g = Graph(n, edge_set)
    assert all(pop(row) == d for row in g.adj)
    return g


def host_graphs():
    rng = random.Random(SEED + 1)
    return [
        ("C5[2]", blow(cycle(5), 2)),
        ("C5[4]", blow(cycle(5), 4)),
        ("K9", complete(9)),
        ("prism4[2]", blow(prism(4), 2)),
        ("prism5[2]", blow(prism(5), 2)),
        ("Petersen", petersen()),
        ("PG2", plane(2)),
        ("PG3", plane(3)),
        ("Wagner", circ(8, [1, 4])),
        ("C9(1,3)", circ(9, [1, 3])),
        ("reg24d4", regular(24, 4, rng)),
        ("reg32d6", regular(32, 6, rng)),
    ]


def subsets(mask):
    current = mask
    while True:
        yield current
        if not current:
            break
        current = (current - 1) & mask


def local_clean(neigh, offer, coins):
    return mask_of(x for x in bits(offer & coins) if not neigh[x] & coins)


def check_early_coins():
    # Exhaust every four-vertex priority graph, neighborhood, offer and ghost word.
    # p=1/(4D); the finite bounds use the exact Bernoulli factor (1-p)^4.
    pairs = list(itertools.combinations(range(4), 2))
    calls = 0
    for code in range(1 << len(pairs)):
        adj = [0] * 4
        for i, (x, y) in enumerate(pairs):
            if code >> i & 1:
                adj[x] |= 1 << y
                adj[y] |= 1 << x
        for offer in range(16):
            m = pop(offer)
            h = sum(
                not (adj[x] >> y) & 1 for x, y in itertools.combinations(bits(offer), 2)
            )
            dry = wet = 0
            for coins in range(16):
                hit = local_clean(adj, offer, coins)
                assert all(not (hit & adj[x]) for x in bits(hit))
                mass = 15 ** (4 - pop(coins))
                if pop(coins) == 1 and coins & offer:
                    assert hit == coins
                if (
                    pop(coins) == 2
                    and not coins & ~offer
                    and all(not adj[x] & coins for x in bits(coins))
                ):
                    assert hit == coins
                dry += mass * (pop(hit) >= 1)
                wet += mass * (pop(hit) >= 2)
            assert dry >= m * 15**3
            assert wet >= h * 15**2
            calls += 1
    # Exact constants including rounding, all coefficients rational.
    sigmas = [Fraction(1, 5), Fraction(1, 4), Fraction(1), Fraction(1, 1000)]
    for sigma in sigmas:
        a, b = Fraction(21, 20), Fraction(6, 5)
        delta = beta = sigma / 8
        eps = sigma * delta**2 * beta**2 / 16
        credit = (1 - eps) * Fraction(12, 25) * sigma * delta**2
        missed = (
            a * delta * (a * delta * Fraction(11, 10) * delta + b * beta * delta + eps)
        )
        assert credit - missed >= Fraction(4, 25) * sigma * delta**2
        assert 1 - 3 * a * delta * beta >= Fraction(9, 10)
        assert Fraction(9, 10) * Fraction(4, 25) * sigma * delta**2 * beta**2 >= 2 * eps
        assert b * Fraction(13, 98) - a / 7 >= Fraction(1, 125)
        assert (sigma - 2 * eps) / 2 > Fraction(12, 25) * sigma
        if sigma == Fraction(1, 5):
            assert 2 * eps == Fraction(1, 102400000)
    assert calls == 1024
    return {
        "graph_offer_pairs": calls,
        "rational_sparsities": [str(sigma) for sigma in sigmas],
    }


def bellman_test():
    # Target neighbors 0,1,2 form one edge; 3 is an exterior priority neighbor.
    adj = [0b1010, 0b0001, 0b1000, 0b0101]
    n, s, k, slack = 3, 2, 3, 0
    subsets_seen = 0

    @lru_cache(None)
    def transition(t):
        counts = Counter()
        for coins in range(16):
            hit = local_clean(adj, t, coins)
            counts[hit] += 3 ** (4 - pop(coins))
        assert sum(counts.values()) == 4**4
        return tuple(counts.items())

    @lru_cache(None)
    def value(marks, age, retired, credits):
        nonlocal subsets_seen
        if credits > slack:
            return Fraction(0)
        if marks == k:
            short = sum(age[x] < s and not ((retired >> x) & 1) for x in range(n))
            return Fraction(short <= slack)
        live = mask_of(x for x in range(n) if age[x] < s and not ((retired >> x) & 1))
        best = Fraction(0)
        for b in (0, 1):
            for t in subsets(live):
                if not b and not t:
                    continue
                aa = tuple(z + ((t >> x) & 1) for x, z in enumerate(age))
                total = sum(
                    mass
                    * value(
                        marks + b,
                        aa,
                        retired | hit,
                        credits + (pop(hit) >= (2 if b else 1)),
                    )
                    for hit, mass in transition(t)
                ) / Fraction(4**4)
                best = max(best, total)
                subsets_seen += 1
        return best

    root = value(0, (0,) * n, 0, 0)
    states = value.cache_info().currsize
    assert (root, states, subsets_seen) == (Fraction(249625, 262144), 656, 1245)
    return {"root": str(root), "states": states, "offer_values": subsets_seen}


def check_loss_projection():
    # Enumerate actual histories against every Lister, all ghost outcomes (including
    # unoffered/painted blockers), comparing physical losses with the local certificate.
    h = Graph(5, [(0, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (3, 4)])
    a, s, k = 0b00111, 1, 3
    checked_moves = losses = 0

    @lru_cache(None)
    def play(living, age, hits, credits):
        nonlocal checked_moves, losses
        for offer in subsets(living):
            if not offer:
                continue
            young = mask_of(x for x in bits(offer & a) if age[x] < s)
            old = (offer & a) & ~young
            for coins in subsets(a):
                selected = local_clean([row & a for row in h.adj], young, coins)
                for stage in (old, offer & ~a):
                    for x in bits(stage):
                        if not h.adj[x] & selected:
                            selected |= 1 << x
                aa = tuple(z + ((offer >> x) & 1) for x, z in enumerate(age))
                early = selected & young
                cc = tuple(
                    z + (pop(early & h.adj[v]) >= (2 if (offer >> v) & 1 else 1))
                    for v, z in zip((3, 4), credits)
                )
                hh = hits | early
                remaining = living & ~selected
                bad = [v for v in bits(remaining) if aa[v] >= k]
                for v in bad:
                    if (a >> v) & 1:
                        assert k - s <= pop(h.adj[v] & a)
                        continue
                    slack = pop(h.adj[v]) - k
                    short = sum(
                        aa[x] < s and not (hh >> x) & 1 for x in bits(h.adj[v] & a)
                    )
                    assert cc[v - 3] <= slack and short <= slack
                    losses += 1
                checked_moves += 1
                if not bad and remaining:
                    play(remaining, aa, hh, cc)

    play((1 << h.n) - 1, (0,) * h.n, 0, (0, 0))
    assert (checked_moves, losses) == (91552, 3514)
    return {"offer_reply_branches": checked_moves, "witnessed_losses": losses}


def rounded_game():
    """All Lister choices against one deterministically rounded K_(3,2) strategy."""
    n, s, k = 3, 2, 3
    A, B = 7, 24

    @lru_cache(None)
    def risk(marks, ages):
        # A successful early vertex and a vertex past its early period both
        # leave this projection permanently. Both satisfy the terminal age test.
        if marks == k:
            return Fraction(all(a == s for a in ages))
        live = mask_of(x for x, a in enumerate(ages) if a < s)
        best = Fraction(0)
        for wet in (0, 1):
            for q in subsets(live):
                if not q and not wet:
                    continue
                expectation = Fraction(0)
                for hit in subsets(q):
                    if pop(hit) >= 1 + wet:
                        continue
                    new = tuple(
                        s if (hit >> x) & 1 else a + ((q >> x) & 1)
                        for x, a in enumerate(ages)
                    )
                    expectation += Fraction(2 ** pop(hit), 3 ** pop(q)) * risk(
                        marks + wet, new
                    )
                best = max(best, expectation)
        return best

    offers = 0

    @lru_cache(None)
    def play(living, age, safe):
        nonlocal offers
        if not living:
            return
        projected = tuple(min(age[x], s) if (living >> x) & 1 else s for x in range(n))
        obligated = (living & B) & ~safe
        current = sum(risk(age[v], projected) for v in bits(obligated))
        assert current < 1  # strict Shearer region on the two coupled obligations
        for offered in subsets(living):
            if not offered:
                continue
            q = mask_of(x for x in bits(offered & A) if age[x] < s)
            best = None
            for hit in subsets(q):
                new = tuple(
                    s if (hit >> x) & 1 else a + ((q >> x) & 1)
                    for x, a in enumerate(projected)
                )
                total = Fraction(0)
                credited = safe
                for v in bits(obligated):
                    wet = (offered >> v) & 1
                    if pop(hit) >= 1 + wet:
                        credited |= 1 << v
                    else:
                        total += risk(age[v] + wet, new)
                key = (total, hit, credited)
                if best is None or key < best:
                    best = key
            total, hit, credited = best
            assert total <= current
            painted = hit | ((offered & A) & ~q)
            if not painted:
                painted |= offered & B
            next_age = tuple(z + ((offered >> x) & 1) for x, z in enumerate(age))
            remaining = living & ~painted
            assert all(next_age[v] < k for v in bits(remaining))
            offers += 1
            play(remaining, next_age, credited)

    single = risk(0, (0,) * n)
    assert 2 * single < 1
    play(A | B, (0,) * 5, 0)
    states = play.cache_info().currsize
    assert (single, states, offers) == (Fraction(319, 729), 1439, 4773)
    return {
        "root_per_vertex": str(single),
        "states": states,
        "lister_offers": offers,
        "losses": 0,
    }


def online_host_schedules(hosts):
    rng = random.Random(SEED + 406)
    rounds = losses = 0
    for _, g in hosts:
        adj = [row ^ (1 << i) for i, row in enumerate(g.closed)]
        d = max(pop(row) for row in adj)
        for trial in range(60):
            A = mask_of(i for i in range(g.m) if rng.random() < 0.22)
            Adeg = max((pop(row & A) for row in adj), default=0)
            k = max(2, d // 2 if trial % 2 else d + 1)
            s = max(1, k - Adeg - 1)
            living, ever_early = g.all, 0
            age, credit = [0] * g.m, [0] * g.m
            while living:
                v = max(bits(living), key=lambda i: age[i] + rng.random())
                if trial % 3 == 0:
                    offer = (adj[v] | (1 << v)) & living
                elif trial % 3 == 1:
                    offer = (1 << v) | mask_of(
                        i for i in bits(living) if rng.random() < 0.4
                    )
                else:
                    window = living & (adj[v] | (1 << v))
                    offer = 1 << v
                    for j in bits(window & ~(1 << v)):
                        if not (offer & ~g.closed[j]):
                            offer |= 1 << j
                early = mask_of(i for i in bits(offer & A) if age[i] < s)
                raw = mask_of(i for i in bits(A) if rng.random() < 0.3)
                success = local_clean([row & A for row in adj], early, raw)
                assert g.independent(success)
                painted = success
                for stage in ((offer & A) & ~early, offer & ~A):
                    for i in bits(stage):
                        if not (adj[i] & painted):
                            painted |= 1 << i
                assert g.independent(painted) and not (painted & ~offer)
                ever_early |= success
                for i in bits(offer):
                    age[i] += 1
                for i in bits(living & ~A):
                    credit[i] += pop(success & adj[i]) >= (2 if (offer >> i) & 1 else 1)
                living &= ~painted
                rounds += 1
                exhausted = [i for i in bits(living) if age[i] == k]
                for i in exhausted:
                    if (A >> i) & 1:
                        assert k - s <= pop(adj[i] & A)
                    else:
                        short = sum(
                            age[x] < s and not (ever_early >> x) & 1
                            for x in bits(adj[i] & A)
                        )
                        assert max(credit[i], short) <= pop(adj[i]) - k
                        losses += 1
                if exhausted:
                    break
    schedules = 60 * len(hosts)
    assert (len(hosts), schedules, rounds, losses) == (12, 720, 30939, 2270)
    return {
        "hosts": len(hosts),
        "schedules": schedules,
        "rounds": rounds,
        "loss_projections": losses,
    }


def localized_masks(g, vertices):
    return [
        mask_of(j for j, f in enumerate(vertices) if (g.closed[e] >> f) & 1 and j != i)
        for i, e in enumerate(vertices)
    ]


def independence_table(adjacency, rate, verify_by_subsets=False):
    """Integer values Z(S, rate) * denominator**|S|, indexed by the subset S."""
    size = len(adjacency)
    num, den = rate.numerator, rate.denominator
    powers = [den**i for i in range(size + 1)]
    values = [1] * (1 << size)
    for mask in range(1, 1 << size):
        vertex = (mask & -mask).bit_length() - 1
        rest = mask & (mask - 1)
        far = rest & ~adjacency[vertex]
        values[mask] = den * values[rest] + num * powers[pop(rest ^ far)] * values[far]
    if verify_by_subsets:
        # Independent oracle: start with individual independent sets, then sum all subsets.
        sums = [
            num ** pop(mask) * powers[size - pop(mask)]
            if all(not adjacency[v] & mask for v in bits(mask))
            else 0
            for mask in range(1 << size)
        ]
        for vertex in range(size):
            for mask in range(1 << size):
                if mask & (1 << vertex):
                    sums[mask] += sums[mask ^ (1 << vertex)]
        assert all(
            sums[m] == values[m] * powers[size - pop(m)] for m in range(1 << size)
        )
    return values, powers


def conditional_probes(hosts):
    # Enumerate all J on the sampled neighborhood window, not only whole offers.
    # Evaluate at lambda=1/4 and attenuation 3/4 and 15/16 on a common integer scale.
    rng = random.Random(SEED + 2)
    count = exterior_count = 0
    maxima = {}
    for name, g in hosts:
        e = rng.randrange(g.m)
        ns = list(bits(g.closed[e] & ~(1 << e)))
        rng.shuffle(ns)
        ns = ns[: min(10, len(ns))]
        adj = localized_masks(g, ns)
        m = len(ns)

        base, _ = independence_table(adj, Fraction(1, 4), verify_by_subsets=True)
        low, _ = independence_table(adj, Fraction(3, 16), verify_by_subsets=True)
        high, _ = independence_table(adj, Fraction(15, 64), verify_by_subsets=True)
        top = Fraction(0)
        for mask in range(1 << m):
            j = pop(mask)
            den = base[mask] * 4 + 4**j
            assert low[mask] * 4 * 5 <= 4 * den * 4**j
            top = max(top, Fraction(4 * high[mask], den * 16**j))
            count += 1
        # Independent brute sums on a marked ball plus exterior for the actual tower step.
        outside = list(bits(g.all & ~g.closed[e]))
        window = [e] + ns[:5] + outside[:3]
        extpos = mask_of(i for i, f in enumerate(window) if f in outside)
        local = localized_masks(g, window)
        laws = defaultdict(lambda: [Fraction(0), Fraction(0)])
        for state in range(1 << len(window)):
            if any(local[i] & state for i in bits(state)):
                continue
            w = Fraction(1, 4) ** pop(state)
            ext = state & extpos
            laws[ext][0] += w
            if not (state & 1):
                laws[ext][1] += w * Fraction(15, 16) ** pop(state & ~ext)
        for ext, (z, discount) in laws.items():
            available = [
                i
                for i, f in enumerate(window)
                if i and f not in outside and not local[i] & ext
            ]
            zz = Fraction(0)
            atten = Fraction(0)
            for proposed in subsets(mask_of(available)):
                if all(not local[i] & proposed for i in bits(proposed)):
                    zz += Fraction(1, 4) ** pop(proposed)
                    atten += Fraction(15, 64) ** pop(proposed)
            assert discount / z == atten / (Fraction(1, 4) + zz)
            exterior_count += 1
        maxima[name] = str(top)
    assert (count, exterior_count) == (12288, 31)
    return {"subsets": count, "exterior_laws": exterior_count, "window_maxima": maxima}


def full_gibbs(hosts):
    # Exact maximum on every subset of one whole neighborhood at both scales.
    # For complete neighborhoods all subsets of the same order agree.
    size_total = 0
    maxima = {}
    for name, g in hosts:
        e = max(range(g.m), key=lambda i: pop(g.closed[i]))
        mask = g.closed[e] ^ (1 << e)
        ns = list(bits(mask))
        cap = 2 * g.delta * (g.delta - 1)
        act = Fraction(2, cap)
        atten = [Fraction(cap, cap + 1), Fraction(cap, cap + 4)]
        if all((g.closed[f] & mask) == mask for f in ns):
            vals = [
                max((1 + i * act * a) / (1 + (i + 1) * act) for i in range(len(ns) + 1))
                for a in atten
            ]
            size_total += len(ns) + 1
        elif len(ns) <= 17:
            local = localized_masks(g, ns)

            base, powers = independence_table(local, act)
            vals = []
            for a in atten:
                new, pp = independence_table(local, act * a)
                top_num, top_den = 0, 1
                for state in range(len(new)):
                    n = pop(state)
                    num = act.denominator * new[state] * powers[n]
                    den = (
                        base[state] * act.denominator + act.numerator * powers[n]
                    ) * pp[n]
                    if num * top_den > den * top_num:
                        top_num, top_den = num, den
                vals.append(Fraction(top_num, top_den))
            size_total += 1 << len(ns)
        else:
            continue
        assert vals[1] == 1 / (1 + act)
        maxima[name] = str(vals[0])
    assert (len(maxima), size_total) == (7, 10394)
    assert maxima["Petersen"] == "186543/208715"
    assert maxima["PG2"] == "3753/4225"
    assert maxima["Wagner"] == "8334/9295"
    return {"cases_per_attenuation": size_total, "maxima": maxima}


def scalar_clique():
    for d in (100, 10_000, 1_000_000):
        m = d // 4
        log_init = math.log(4 * (d * d + 1))
        # Factor for an arbitrary fugacity is at least exp(-theta) m/(m+1).
        assert log_init >= d * math.log1p(1 / m)
    for d in (6, 12, 30):
        for m in (0, 1, d // 2):
            lam, atten = Fraction(2, d), Fraction(9, 10)
            den = 1 + (m + 1) * lam
            lhs = (1 + m * lam * atten) / den
            assert lhs == 1 - (lam + m * lam * (1 - atten)) / den
            assert lhs >= atten * Fraction(m, m + 1)
    return {"large_degree_scales": [100, 10000, 1000000], "exact_clique_moments": 9}


def lobes(d, uneven):
    # Central edge is 0--1. Each of two incident bipartite blocks is K_(d,d-1).
    edges = [(0, 1)]
    offset = 2
    groups = []
    for root in range(2):
        inner = list(range(offset, offset + d - 1))
        outer = [root] + list(range(offset + d - 1, offset + 2 * d - 2))
        block = [(a, b) for a in inner for b in outer]
        if uneven and root:
            block.pop()
        groups.append(block)
        edges.extend(block)
        offset += 2 * (d - 1)
    g = Graph(offset, edges)
    return g, g.eid(0, 1), [mask_of(g.eid(x, y) for x, y in group) for group in groups]


def clique_number(g, mask):
    @lru_cache(None)
    def visit(s):
        if not s:
            return 0
        v = next(bits(s))
        rem = s & (s - 1)
        return max(visit(rem), 1 + visit(rem & g.closed[v]))

    return visit(mask)


def check_clique_budget():
    for d in (3, 4):
        for uneven in (False, True):
            g, e, (left, right) = lobes(d, uneven)
            ns = g.closed[e] ^ (1 << e)
            assert ns == left | right and not left & right
            assert pop(ns) == 2 * d * (d - 1) - uneven
            assert clique_number(g, ns) == d * (d - 1)
            for f in bits(left):
                assert clique_number(g, ns ^ (1 << f)) == d * (d - 1) - uneven
    # Exact disjoint clique polynomials on a tree branch (J is an actual offer).
    for d in (3, 4, 5):
        edges = [(0, 1)]
        nxt = 2
        branch = []
        for root in (0, 1):
            for _ in range(d - 1):
                vertex = nxt
                nxt += 1
                edges.append((root, vertex))
                row = [(vertex, i) for i in range(nxt, nxt + d - 1)]
                nxt += d - 1
                edges.extend(row)
                if root == 0:
                    branch.append(row)
        g = Graph(nxt, edges)
        assert pop(g.closed[g.eid(0, 1)]) - 1 == 2 * d * (d - 1)
        for j in range(d):
            allowed = mask_of(g.eid(a, b) for row in branch[:j] for a, b in row)
            assert allowed & ~g.closed[g.eid(0, 1)] == 0
            h = Counter(pop(i) for i in subsets(allowed) if g.independent(i))
            assert h == {i: math.comb(j, i) * (d - 1) ** i for i in range(j + 1)}
    for d in (20, 100, 1000):
        D = 2 * d * (d - 1)
        theta = math.log(D) ** 2 / D
        for lam in (1 / D, 1 / d, 1, 1e8):
            effective = theta + math.log(4 * (D**2 + 1)) / D
            w = (d - 1) * lam
            j = max(0, math.ceil(math.log(lam / effective) / math.log1p(w)))
            assert 0 <= j <= d - 1
            # Stable negative log of the explicit miss factor.
            logz = j * math.log1p(w)
            rate = math.log1p(lam * math.exp(-logz))
            rate += j * (math.log1p(w) - math.log1p(w * math.exp(-theta)))
            assert (
                rate
                <= effective * (3 + max(0, math.log(1 / ((d - 1) * effective)))) + 1e-11
            )
    return {
        "two_block_hosts": 4,
        "tree_degrees": [3, 4, 5],
        "numerical_tree_parameters": 12,
    }


def geometry(hosts):
    plane_counts = {}
    for name, g in hosts:
        if name.startswith("PG"):
            pair_counts = set()
            for e, (u, v) in enumerate(g.edges):
                ns = g.closed[e] ^ (1 << e)
                central = g.inc[u] | g.inc[v]
                for f in bits(ns & ~central):
                    assert pop(ns & g.closed[f]) - 1 <= 8 * g.delta
                pair_counts.add(sum(pop(ns & g.closed[f]) - 1 for f in bits(ns)) // 2)
            assert len(pair_counts) == 1
            plane_counts[name] = pair_counts.pop()
    assert plane_counts == {"PG2": 34, "PG3": 114}
    lifts = 0
    for base in (cycle(5), petersen(), prism(4), biclique(2, 5), plane(2)):
        for t in (2, 3):
            g = blow(base, t)
            for e, (u, v) in enumerate(g.edges):
                proj = base.eid(u // t, v // t)
                projected = Counter(
                    base.eid(g.edges[f][0] // t, g.edges[f][1] // t)
                    for f in bits(g.closed[e])
                )
                lifts += 1
                assert projected == {b: t * t for b in bits(base.closed[proj])}
    asymmetric_edges = 0
    for a, b in ((2, 3), (3, 5)):
        base = biclique(b, a)
        edges = [(x, y) for x, y in base.edges if (x + 2 * y) % 5 != 1]
        base = Graph(a + b, edges)
        bags = [list(range(x * a, (x + 1) * a)) for x in range(b)]
        bags += [list(range(a * b + y * b, a * b + (y + 1) * b)) for y in range(a)]
        g = Graph(
            2 * a * b, ((i, j) for u, v in edges for i in bags[u] for j in bags[v])
        )
        r = a * b
        assert g.delta <= r
        for i, (u, v) in enumerate(base.edges):
            e = g.eid(bags[u][0], bags[v][0])

            def counts(graph, e):
                ns = graph.closed[e] ^ (1 << e)
                return pop(ns), sum(
                    pop(ns & graph.closed[f]) - 1 for f in bits(ns)
                ) // 2

            deg, inside = counts(base, i)
            _, lifted = counts(g, e)
            asymmetric_edges += 1
            assert lifted == inside * r * r + deg * (
                math.comb(r, 2) + r * (r - 1)
            ) + math.comb(r - 1, 2)
    # Independent exact-coordinate recursion for the opportunity risk in a fiber.
    p = Fraction(1, 3)

    def risk(h, n):
        return sum(
            math.comb(h, j) * p**j * (1 - p) ** (h - j) for j in range(min(h + 1, n))
        )

    recursion_checks = 0
    for h in range(1, 10):
        for n in range(1, 8):
            recursion_checks += 1
            assert risk(h, n) == (1 - p) * risk(h - 1, n) + p * risk(h - 1, n - 1)
    return {
        "plane_neighborhood_edges": plane_counts,
        "equal_twin_edge_lifts": lifts,
        "asymmetric_fibers": asymmetric_edges,
        "binomial_recursions": recursion_checks,
    }


def clipped_shearer():
    """Check the clipped deletion identity, including boundary and disconnected cases."""

    def polynomials(graph, y):
        full = (1 << graph.n) - 1
        exact = {}
        clipped = {}
        for subset in range(full + 1):
            value = sum(
                (-1) ** pop(piece) * math.prod(y[v] for v in bits(piece))
                for piece in subsets(subset)
                if all(not graph.adj[v] & piece for v in bits(piece))
            )
            exact[subset] = value
            clipped[subset] = value if all(exact[t] > 0 for t in subsets(subset)) else 0
            for v in bits(subset):
                rest = subset ^ (1 << v)
                assert clipped[subset] == max(
                    0, clipped[rest] - y[v] * clipped[rest & ~graph.adj[v]]
                )
        return clipped

    path = Graph(3, [(0, 1), (1, 2)])
    independent_edges = Graph(4, [(0, 1), (2, 3)])
    grid = [0, Fraction(1, 3), Fraction(2, 3), 1]
    vectors = 0
    for graph in (path, independent_edges):
        for vector in itertools.product(grid, repeat=graph.n):
            polynomials(graph, vector)
            vectors += 1
    # The remote endpoints are independent. The middle risk sees both endpoints.
    x = (Fraction(1, 4), Fraction(1, 16), Fraction(1, 4))
    baseline = polynomials(path, x)
    law = [
        ((left, left * right, right), Fraction(3 ** (2 - left - right), 16))
        for left, right in itertools.product((0, 1), repeat=2)
    ]
    for v in range(path.n):
        exterior = tuple(bits(7 & ~((1 << v) | path.adj[v])))
        fibres = defaultdict(lambda: [0, 0])
        for y, probability in law:
            key = tuple(y[w] for w in exterior)
            fibres[key][0] += probability
            fibres[key][1] += probability * y[v]
        assert all(weighted <= x[v] * mass for mass, weighted in fibres.values())
    expected = Counter()
    admissible = 0
    for y, probability in law:
        values = polynomials(path, y)
        admissible += values[7] > 0
        for subset, value in values.items():
            expected[subset] += probability * value
    for subset in range(1, 8):
        for v in bits(subset):
            rest = subset ^ (1 << v)
            assert (
                expected[subset] * baseline[rest]
                >= baseline[subset] * expected[rest]
                > 0
            )
    assert admissible == 1
    return {
        "grid_vectors": vectors,
        "correlated_outcomes": len(law),
        "admissible_outcomes": admissible,
    }


def neighborhood_witnesses(hosts):
    """Check the four-cycle correction and the witness inequality at each regular host edge."""
    roots = 0
    for _, graph in hosts:
        d = graph.delta
        assert all(pop(row) == d for row in graph.adj)
        for root, (u, v) in enumerate(graph.edges):
            central = (1 << u) | (1 << v)
            side = (graph.adj[u] | graph.adj[v]) & ~central
            neighborhood = graph.closed[root] ^ (1 << root)
            outside = ((1 << graph.n) - 1) & ~(side | central)
            inner = sum(pop(graph.adj[x] & side) for x in bits(side)) // 2
            boundary = sum(pop(graph.adj[y] & side) for y in bits(outside))
            assert pop(neighborhood) == d * pop(side) - inner
            assert boundary == d * pop(side) - 2 * inner - 2 * (d - 1)
            gamma = sum(
                pop(graph.adj[y] & side) * (d - pop(graph.adj[y] & side))
                for y in bits(outside)
            )
            codegrees = [
                pop(graph.adj[i] & graph.adj[j] & outside)
                for i, j in itertools.combinations(bits(side), 2)
            ]
            assert 2 * sum(codegrees) == (d - 1) * boundary - gamma
            cycles = sum(math.comb(c, 2) for c in codegrees)
            twice_internal = sum(
                pop(graph.closed[f] & neighborhood) - 1 for f in bits(neighborhood)
            )
            assert (
                twice_internal <= 2 * d * d * pop(neighborhood) - d * gamma - 4 * cycles
            )
            assert twice_internal <= 3 * d**4 + 2 * d**3
            roots += 1
    return {"regular_host_edges": roots}


def slot_injections():
    """Enumerate priorities and private permutations on a six-cycle with a pendant leaf."""
    neighbors = ((0, 1), (1, 2), (0, 2), (2,))
    graph = Graph(7, [(x, 3 + y) for y, row in enumerate(neighbors) for x in row])
    centers = range(3)
    slots = tuple(itertools.permutations(range(3)))
    tested = 0
    selected_counts = Counter()
    for order in itertools.permutations(centers):
        rank = {x: i for i, x in enumerate(order)}
        owners = [min(row, key=rank.get) for row in neighbors]
        by_leaf = Counter()
        for permutations in itertools.product(slots, repeat=3):
            assigned = {}
            for x in order:
                forbidden = {
                    value for y, value in assigned.items() if x in neighbors[y]
                }
                available = [slot for slot in permutations[x] if slot not in forbidden]
                owned = [y for y, owner in enumerate(owners) if owner == x]
                assert len(available) >= len(owned)
                assigned.update(zip(owned, available))
            for slot in range(3):
                matching = mask_of(
                    graph.eid(owners[y], 3 + y)
                    for y, value in assigned.items()
                    if value == slot
                )
                assert graph.independent(matching)
            for y, value in assigned.items():
                if value == 0:
                    by_leaf[y] += 1
                    selected_counts[owners[y], y] += 1
            tested += 1
        assert all(3 * by_leaf[y] == len(slots) ** 3 for y in range(len(neighbors)))
    for y, row in enumerate(neighbors):
        for x in row:
            assert Fraction(selected_counts[x, y], tested) == Fraction(1, 3 * len(row))
    return {"priorities_and_permutations": tested, "edge_marginals": graph.m}


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are active.")
    hosts = host_graphs()
    for _, graph in hosts:
        graph.check_square()
    results = {
        "seed": SEED,
        "early_coins": check_early_coins(),
        "adaptive_local_game": bellman_test(),
        "physical_game": check_loss_projection(),
        "rounded_game": rounded_game(),
        "stress_games": online_host_schedules(hosts),
        "gibbs": conditional_probes(hosts),
        "whole_neighborhoods": full_gibbs(hosts),
        "scalar_cliques": scalar_clique(),
        "barrier_hosts": check_clique_budget(),
        "geometry": geometry(hosts),
        "neighborhood_witnesses": neighborhood_witnesses(hosts),
        "slot_injections": slot_injections(),
        "conditional_rounding": clipped_shearer(),
    }
    result_text = json.dumps(results, indent=2, sort_keys=True) + "\n"
    Path(__file__).with_name("verification_summary.json").write_text(
        result_text, encoding="utf-8"
    )
    print("All finite checks passed.")
    for key, result in results.items():
        if isinstance(result, dict):
            print(
                f"{key}: "
                + ", ".join(
                    f"{k}={v}" for k, v in result.items() if not isinstance(v, dict)
                )
            )
    print("Wrote verification_summary.json.")


if __name__ == "__main__":
    main()
