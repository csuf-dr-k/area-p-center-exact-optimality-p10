#!/usr/bin/env python3
"""Untrusted re-implementation of the three finite exclusion instances (statistics + data).

Independent of the handoff scripts (which are NOT executed).  Reads only the witness
data files.  Candidate set = the minimal set needed by the vertex lemma (V1 corners X x Y,
V2 circle/vertical-line upper point, V3 circle/horizontal-line right point,
V4 circle/circle both points, V5 rightmost point), with the same integer rounding
formulas as the reference (so it is a subset of the reference candidate set).

usage: pipeline.py {corner|side|complement} [--csp]
"""
import sys, json, time
from math import isqrt
from pathlib import Path
import numpy as np

D = 1_000_000
R = 218_240
K = 10**9
RHO = R + 3
RR = R * R
RHO2 = RHO * RHO
PROJ = Path(__file__).resolve().parent.parent
REF = PROJ / "handoff/p10_lean_handoff/reference/p10_nonattainment_verified"
ANCH = [(D * i // 2, D * j // 2) for i in range(3) for j in range(3)]  # index 3i+j
PROFILES = ((29999, 29999, 44999), (19999, 29999, 57999), (14999, 19999, 74999),
            (19999, 44999, 39999), (39999, 19999, 42999), (44999, 14999, 44999),
            (9999, 34999, 64999), (24999, 29999, 51999), (34999, 34999, 29999))


def read_pts(path):
    pts = [tuple(map(int, l.split())) for l in path.read_text().splitlines() if l.strip()]
    return pts


def layouts():
    """18 layouts (H1,V1,...,H9,V9); each a list of 10 boxes (lo,hi,bot,top)."""
    res = []
    for o, t, m in PROFILES:
        H = []
        for i in range(3):
            for j in range(3):
                if j == 1:
                    u = (0, 666667, D)[i]
                    H.append((u - m, u + m, 0, D))
                else:
                    u = (166667, 500000, 833333)[i]
                    v = 140883 if j == 0 else 859117
                    H.append((u - o, u + o, v - t, v + t))
        H.append((333333 - m, 333333 + m, 0, D))
        V = [(H[3 * j + i][2], H[3 * j + i][3], H[3 * j + i][0], H[3 * j + i][1])
             for i in range(3) for j in range(3)]
        V.append((H[9][2], H[9][3], H[9][0], H[9][1]))
        res.extend([H, V])
    return res


def instance(name):
    if name == "corner":
        P = read_pts(REF / "previous_boundary_certificates/p10_classIII/witness.txt")
        ebox = (0, R, 0, R)
        X, Y = [0, R], [0, R]
        B = []
        anchors_in_Q = False
    elif name == "side":
        P = read_pts(REF / "previous_boundary_certificates/p10_classII/witness.txt")
        ebox = (0, R, R, D // 2)
        X, Y = [0, R], [R, D // 2]
        B = []
        anchors_in_Q = False
    elif name == "complement":
        P = sorted(set(read_pts(REF / "results/witness.txt")))
        ebox = (R, D // 2, R, D // 2)
        B = layouts()
        Xs = {0, D, R, D // 2}
        Ys = set(Xs)
        for lay in B:
            for lo, hi, bot, top in lay:
                Xs.update(v for v in (lo, hi) if 0 < v < D)
                Ys.update(v for v in (bot, top) if 0 < v < D)
        X, Y = sorted(Xs), sorted(Ys)
        anchors_in_Q = True
    else:
        raise SystemExit("unknown instance")
    assert len(set(P)) == len(P)
    assert all(a in P for a in ANCH)
    assert all(0 <= x <= D and 0 <= y <= D for x, y in P)
    return dict(name=name, P=P, ebox=ebox, X=X, Y=Y, B=B, anchors_in_Q=anchors_in_Q)


def candidates(inst):
    """Return list of (x, y, tag) with tag in {'cc','vl','hl','co','ex'}."""
    P, X, Y = inst["P"], inst["X"], inst["Y"]
    C = []
    for a in X:
        for b in Y:
            C.append((a, b, "co"))
    for (x, y) in P:
        C.append((x + R, y, "ex"))
        for a in X:
            e = RR - (a - x) ** 2
            if e >= 0:
                C.append((a, y + isqrt(e), "vl"))
        for b in Y:
            e = RR - (b - y) ** 2
            if e >= 0:
                C.append((x + isqrt(e), b, "hl"))
    n = len(P)
    for s in range(n):
        x, y = P[s]
        for t in range(s + 1, n):
            u, v = P[t]
            dx, dy = u - x, v - y
            L = dx * dx + dy * dy
            if L > 4 * RR:
                continue
            k = isqrt(((4 * RR - L) * K * K) // L)
            C.append((((x + u) * K - dy * k) // (2 * K), ((y + v) * K + dx * k) // (2 * K), "cc"))
            C.append((((x + u) * K + dy * k) // (2 * K), ((y + v) * K - dx * k) // (2 * K), "cc"))
    return C


def groups_of(inst, x, y):
    g = []
    for i, (a, b) in enumerate(ANCH):
        if (x - a) ** 2 + (y - b) ** 2 <= RHO2:
            g.append(i)
    lo, hi, bot, top = inst["ebox"]
    if lo - 2 <= x <= hi + 2 and bot - 2 <= y <= top + 2:
        g.append(9)
    return g


def masks(inst, C):
    P = np.array(inst["P"], dtype=np.int64)
    n = len(P)
    B = inst["B"]
    inQ = inst["anchors_in_Q"]
    out = [dict() for _ in range(10)]  # mask -> count
    elig = [0] * 10
    pts = []
    for (x, y, tag) in C:
        if inQ and not (-2 <= x <= D + 2 and -2 <= y <= D + 2):
            continue
        g = groups_of(inst, x, y)
        if g:
            pts.append((x, y, g))
    xs = np.array([p[0] for p in pts], dtype=np.int64)
    ys = np.array([p[1] for p in pts], dtype=np.int64)
    # mask bits as python ints, chunked numpy
    W = 64
    nwords = (n + W - 1) // W
    res = []
    CH = 4096
    for a in range(0, len(pts), CH):
        bx = xs[a:a + CH, None]; by = ys[a:a + CH, None]
        near = (bx - P[None, :, 0]) ** 2 + (by - P[None, :, 1]) ** 2 <= RHO2
        pad = np.zeros((near.shape[0], nwords * W), dtype=bool)
        pad[:, :n] = near
        packed = np.packbits(pad.reshape(near.shape[0], -1), axis=1, bitorder="little")
        for r in range(near.shape[0]):
            res.append(int.from_bytes(packed[r].tobytes(), "little"))
    for (x, y, g), m in zip(pts, res):
        for i in g:
            v = m
            for k, lay in enumerate(B):
                lo, hi, bot, top = lay[i]
                if ((0 < lo < D and x <= lo + 2) or (0 < hi < D and x >= hi - 2) or
                        (0 < bot < D and y <= bot + 2) or (0 < top < D and y >= top - 2)):
                    v |= 1 << (n + k)
            out[i][v] = out[i].get(v, 0) + 1
            elig[i] += 1
    return out, elig, len(pts)


def prune(S):
    keep = []
    for m in sorted(S, key=lambda a: (-a.bit_count(), a)):
        if not any(m & v == m for v in keep):
            keep.append(m)
    return keep


def csp(M, nreq):
    """Exact search identical in logic to the documented propagation/branching rules."""
    SUP = []
    for group in M:
        ss = [0] * nreq
        for k, mask in enumerate(group):
            b = mask
            while b:
                low = b & -b
                b -= low
                ss[low.bit_length() - 1] |= 1 << k
        SUP.append(ss)
    nodes = 0
    stats = dict(forced=0, rounds=0)
    sys.setrecursionlimit(100000)

    def rec(dom):
        nonlocal nodes
        nodes += 1
        dom = list(dom)
        while True:
            stats["rounds"] += 1
            if not all(dom):
                return False
            forced = {}
            best = None
            score = None
            sizes = [d.bit_count() for d in dom]
            for j in range(nreq):
                opts = []
                guaranteed = False
                for i, d in enumerate(dom):
                    c = d & SUP[i][j]
                    if c == d:
                        guaranteed = True
                        break
                    if c:
                        opts.append((i, c))
                if guaranteed:
                    continue
                if not opts:
                    return False
                if len(opts) == 1:
                    i, c = opts[0]
                    forced[i] = forced.get(i, dom[i]) & c
                    stats["forced"] += 1
                elif not forced:
                    s = (len(opts), sum(1000000 * c.bit_count() // sizes[i] for i, c in opts))
                    if score is None or s < score:
                        score = s
                        best = opts
            if forced:
                for i, c in forced.items():
                    dom[i] = c
                continue
            if best is None:
                return True
            for i, c in best:
                nxt = dom.copy()
                nxt[i] = c
                if rec(tuple(nxt)):
                    return True
            return False

    ans = rec(tuple((1 << len(g)) - 1 for g in M))
    return ans, nodes, stats


def main():
    name = sys.argv[1]
    t0 = time.time()
    inst = instance(name)
    n = len(inst["P"])
    C = candidates(inst)
    tags = {}
    for c in C:
        tags[c[2]] = tags.get(c[2], 0) + 1
    print("instance", name, "witnesses", n, "X", len(inst["X"]), "Y", len(inst["Y"]),
          "candidates", len(C), "by type", tags, "distinct", len(set((x, y) for x, y, _ in C)),
          f"{time.time()-t0:.1f}s", flush=True)
    out, elig, npts = masks(inst, C)
    print("eligible candidate points", npts, "group incidences", elig, f"{time.time()-t0:.1f}s", flush=True)
    distinct = [len(o) for o in out]
    from multiprocessing import get_context
    with get_context("fork").Pool(10) as pool:
        M = pool.map(prune, [list(o.keys()) for o in out], chunksize=1)
    print("distinct masks", distinct, sum(distinct), "pruned", [len(m) for m in M], sum(len(m) for m in M),
          f"{time.time()-t0:.1f}s", flush=True)
    if "--csp" in sys.argv:
        ans, nodes, stats = csp(M, n + len(inst["B"]))
        print("feasible", ans, "nodes", nodes, stats, f"{time.time()-t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
