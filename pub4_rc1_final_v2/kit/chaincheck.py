# Case (a): every symmetry-breaking condition r_x >= s r_y of conaa.txt is justified by the chain argument.
# Pure-stdlib arbitrary-precision integer version (zero numpy, zero floats, Python 3.9+ -B -I -W error clean).
import collections
import itertools
from fractions import Fraction as F

PAIRS = [(1 << i | 1 << j, i, j) for i in range(4) for j in range(i + 1, 4)]


def nf_tuple(k):
    a0 = k[1]
    a1 = k[2]
    a2 = k[4]
    a3 = k[8]
    out = [
        (k[x] - (a0 if x & 1 else 0) - (a1 if x & 2 else 0) - (a2 if x & 4 else 0) - (a3 if x & 8 else 0)) & 3
        for x in range(16)
    ]
    for p, i, j in PAIRS:
        c = out[p] >> 1
        if c:
            out = [(out[x] - (2 if ((x >> i) & (x >> j) & 1) else 0)) & 3 for x in range(16)]
    return tuple(out)


def build_gl4():
    G = []
    for c0 in range(1, 16):
        for c1 in range(1, 16):
            if c1 == c0:
                continue
            s01 = c0 ^ c1
            span2 = {0, c0, c1, s01}
            for c2 in range(1, 16):
                if c2 in span2:
                    continue
                span3 = span2 | {x ^ c2 for x in span2}
                for c3 in range(1, 16):
                    if c3 in span3:
                        continue
                    g = [0] * 16
                    g[1] = c0
                    g[2] = c1
                    g[3] = s01
                    g[4] = c2
                    g[5] = c2 ^ c0
                    g[6] = c2 ^ c1
                    g[7] = c2 ^ s01
                    for x in range(8):
                        g[8 | x] = g[x] ^ c3
                    G.append(tuple(g))
    assert len(G) == 20160
    return G


def main():
    G = build_gl4()
    with open("./orba.txt") as f:
        K = [tuple(map(int, line.split()[:16])) for line in f if line.strip()]
    with open("./conaa.txt") as f:
        toks = f.read().split()
    it = iter(toks)
    tot = 0
    mass = F(0)
    bad = 0
    rest = []
    for o in range(59):
        ncon = int(next(it))
        con = [(int(next(it)), int(next(it)), int(next(it))) for _ in range(ncon)]
        ko = K[o]
        S = []
        for g in G:
            pos = tuple(ko[g[x]] for x in range(16))
            if nf_tuple(pos) == ko:
                S.append((1, g))
            neg = tuple((-v) & 3 for v in pos)
            if nf_tuple(neg) == ko:
                S.append((-1, g))
        n0 = len(S)
        mass += F(1, n0)
        i = 0
        chain = []
        while i < len(con):
            x = con[i][0]
            grp = []
            while i < len(con) and con[i][0] == x:
                grp.append(con[i][1:])
                i += 1
            orb = {(g[x], s) for s, g in S}
            for y, s in grp:
                tot += 1
                if (y, s) not in orb:
                    bad += 1
            full = (set(grp) | {(x, 1)}) == orb
            chain.append((x, len(orb), full))
            S = [(s, g) for s, g in S if s == 1 and g[x] == x]
        rest.append(len(S))
        if o < 3 or n0 > 1000:
            print("chart", o, "stabiliser", n0, "chain (point, orbit size, all conditions listed)", chain, "left", len(S))
    assert next(it, None) is None, "Trailing tokens in conaa.txt"
    print(
        "conditions checked",
        tot,
        "not justified",
        bad,
        "| sum of 1/|Stab|",
        mass,
        "expected",
        F(65536, 40320),
        "| groups left after the chain:",
        collections.Counter(rest),
    )
    raise SystemExit(int(bad != 0 or mass != F(65536, 40320)))


if __name__ == "__main__":
    main()
