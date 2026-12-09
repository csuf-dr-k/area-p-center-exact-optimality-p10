#!/usr/bin/env python3
"""Statistics for kernel-certificate design (untrusted; uses pipeline.py).

usage: stats.py {corner|side|complement}
Reports: CSP mask-visit cost of a row-form checker; cluster structure when every
eligible candidate incidence is assigned to a dominating pruned mask.
"""
import sys, time, pickle
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
import numpy as np
from multiprocessing import get_context
import pipeline as pl


def prune_with_dom(args):
    items = args  # list of (mask)
    keep = []
    dom = {}
    for m in sorted(items, key=lambda a: (-a.bit_count(), a)):
        hit = None
        for idx, v in enumerate(keep):
            if m & v == m:
                hit = idx
                break
        if hit is None:
            dom[m] = len(keep)
            keep.append(m)
        else:
            dom[m] = hit
    return keep, dom


def csp_cost(M, nreq):
    """Row-form checker cost model: per propagation round, scan all domain masks."""
    FULL = (1 << nreq) - 1
    visits = 0
    rounds = 0
    nodes = 0
    sys.setrecursionlimit(100000)

    def rec(dom):
        nonlocal visits, rounds, nodes
        nodes += 1
        dom = [list(d) for d in dom]
        while True:
            rounds += 1
            if not all(dom):
                return False
            U = []
            I = []
            for d in dom:
                visits += len(d)
                u = 0
                it = FULL
                for m in d:
                    u |= m
                    it &= m
                U.append(u)
                I.append(it)
            seen = 0
            mult = 0
            for u in U:
                mult |= seen & u
                seen |= u
            if FULL & ~seen:
                return False
            changed = False
            for i in range(10):
                f = U[i] & ~mult  # requirements only group i supports
                if f & ~I[i]:
                    visits += len(dom[i])
                    dom[i] = [m for m in dom[i] if m & f == f]
                    changed = True
            if changed:
                continue
            guar = 0
            for it in I:
                guar |= it
            todo = FULL & ~guar
            if not todo:
                return True
            # branch: requirement with fewest supporting groups, tie by size reduction
            best = None
            score = None
            sizes = [len(d) for d in dom]
            b = todo
            while b:
                low = b & -b
                b -= low
                j = low.bit_length() - 1
                opts = []
                for i, d in enumerate(dom):
                    if (U[i] >> j) & 1:
                        c = sum(1 for m in d if (m >> j) & 1)
                        opts.append((i, c))
                s = (len(opts), sum(1000000 * c // sizes[i] for i, c in opts))
                if score is None or s < score:
                    score = s
                    best = (j, opts)
            j, opts = best
            for i, _ in opts:
                visits += len(dom[i])
                nxt = [list(d) for d in dom]
                nxt[i] = [m for m in dom[i] if (m >> j) & 1]
                if rec(nxt):
                    return True
            return False

    ans = rec([list(g) for g in M])
    return ans, nodes, rounds, visits


def main():
    name = sys.argv[1]
    t0 = time.time()
    inst = pl.instance(name)
    n = len(inst["P"])
    C = pl.candidates(inst)
    out, elig, npts = pl.masks(inst, C)
    print("masks done", f"{time.time()-t0:.1f}s", flush=True)
    with get_context("fork").Pool(10) as pool:
        res = pool.map(prune_with_dom, [list(o.keys()) for o in out], chunksize=1)
    M = [r[0] for r in res]
    print("pruned", [len(m) for m in M], f"{time.time()-t0:.1f}s", flush=True)
    ans, nodes, rounds, visits = csp_cost(M, n + len(inst["B"]))
    print("row-form CSP: feasible", ans, "nodes", nodes, "rounds", rounds, "mask visits", visits,
          f"{time.time()-t0:.1f}s", flush=True)
    pickle.dump(dict(M=M, dom=[r[1] for r in res]), open(f"/tmp/claude-1001/-home-pkalczynski--claude-spares-spare-Yr2AJj/f29bf29a-62fb-4cd9-a6ab-e32e72083701/scratchpad/{name}_M.pkl", "wb"))


if __name__ == "__main__":
    main()
