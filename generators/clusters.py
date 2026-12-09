#!/usr/bin/env python3
"""Cluster statistics: assign each eligible candidate incidence to a dominating pruned mask.

usage: clusters.py {corner|side|complement} [G]   (G = grid cells per side for the witness index)
Requires scratchpad/<name>_M.pkl from stats.py.
"""
import sys, time, pickle
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
import pipeline as pl

SCR = Path("/tmp/claude-1001/-home-pkalczynski--claude-spares-spare-Yr2AJj/f29bf29a-62fb-4cd9-a6ab-e32e72083701/scratchpad")


def main():
    name = sys.argv[1]
    G = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    t0 = time.time()
    inst = pl.instance(name)
    P = inst["P"]
    n = len(P)
    B = inst["B"]
    d = pickle.load(open(SCR / f"{name}_M.pkl", "rb"))
    M, dom = d["M"], d["dom"]
    C = pl.candidates(inst)
    Pa = np.array(P, dtype=np.int64)
    inc = []  # (group, x, y, mask)
    for (x, y, tag) in C:
        if inst["anchors_in_Q"] and not (-2 <= x <= pl.D + 2 and -2 <= y <= pl.D + 2):
            continue
        g = pl.groups_of(inst, x, y)
        if not g:
            continue
        near = ((x - Pa[:, 0]) ** 2 + (y - Pa[:, 1]) ** 2 <= pl.RHO2)
        m = 0
        for j in np.nonzero(near)[0]:
            m |= 1 << int(j)
        for i in g:
            v = m
            for k, lay in enumerate(B):
                lo, hi, bot, top = lay[i]
                if ((0 < lo < pl.D and x <= lo + 2) or (0 < hi < pl.D and x >= hi - 2) or
                        (0 < bot < pl.D and y <= bot + 2) or (0 < top < pl.D and y >= top - 2)):
                    v |= 1 << (n + k)
            inc.append((i, x, y, v))
    print("incidences", len(inc), f"{time.time()-t0:.1f}s", flush=True)
    clusters = {}
    for (i, x, y, v) in inc:
        c = dom[i][v]
        clusters.setdefault((i, c), []).append((x, y))
    sizes = np.array([len(v) for v in clusters.values()])
    print("clusters used", len(clusters), "of", sum(len(m) for m in M), "sizes: mean %.1f max %d median %d" %
          (sizes.mean(), sizes.max(), np.median(sizes)), flush=True)
    # bbox diameters
    diam = []
    for (i, c), pts in clusters.items():
        xs = [p[0] for p in pts]; ys = [p[1] for p in pts]
        diam.append(max(max(xs) - min(xs), max(ys) - min(ys)))
    diam = np.array(diam)
    print("bbox side (units): median %d p90 %d p99 %d max %d" % (np.median(diam), np.percentile(diam, 90),
          np.percentile(diam, 99), diam.max()), flush=True)
    # dominance work model with grid cells
    g = (pl.D + 1 + G - 1) // G
    cell_of = {}
    for j, (x, y) in enumerate(P):
        cell_of.setdefault((min(x // g, G - 1), min(y // g, G - 1)), []).append(j)
    cellbits = {k: sum(1 << j for j in v) for k, v in cell_of.items()}
    tot_cells = 0
    tot_nonsub = 0
    tot_bbox_tests = 0
    tot_lane_tests = 0
    for (i, c), pts in clusters.items():
        m = M[i][c]
        xs = [p[0] for p in pts]; ys = [p[1] for p in pts]
        x0, x1, y0, y1 = min(xs), max(xs), min(ys), max(ys)
        for (cx, cy), bits in cellbits.items():
            tot_cells += 1
            if bits & ~m == 0:
                continue
            tot_nonsub += 1
            # cell box vs bbox distance
            bx0, bx1, by0, by1 = cx * g, (cx + 1) * g, cy * g, (cy + 1) * g
            gx = max(0, bx0 - x1, x0 - bx1); gy = max(0, by0 - y1, y0 - by1)
            if gx * gx + gy * gy > pl.RHO2:
                continue
            for j in cell_of[(cx, cy)]:
                if (m >> j) & 1:
                    continue
                tot_bbox_tests += 1
                wx, wy = P[j]
                gx = max(0, wx - x1, x0 - wx); gy = max(0, wy - y1, y0 - wy)
                if gx * gx + gy * gy > pl.RHO2:
                    continue
                tot_lane_tests += len(pts)
    print(f"grid {G}x{G}: cell visits {tot_cells}, non-subset cells {tot_nonsub}, witness-bbox tests {tot_bbox_tests}, "
          f"lane tests {tot_lane_tests}", f"{time.time()-t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
