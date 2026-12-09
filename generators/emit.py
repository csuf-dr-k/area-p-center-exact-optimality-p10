#!/usr/bin/env python3
"""Untrusted certificate emitter: exact Python mirror of parts/F_comp.lean.

usage: emit.py {corner|side|complement} OUT.lean [--grid N] [--prefix NAME] [--maxcells K]

Produces a Lean part (no imports) with instance data, mask tables, quadtree, per-cell
cluster streams, branching data and `decide +kernel` theorems.  Nothing here is trusted:
Lean recomputes everything and checks it.
"""
import sys, time, argparse
from math import isqrt
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import pipeline as pl

sys.set_int_max_str_digits(0)
RR = 218240
R2 = RR * RR
FR2 = 4 * R2
RHO2 = (RR + 3) ** 2
RLO2 = (RR - 3) ** 2
KK = 10 ** 9
K2 = KK * KK
TK = 2 * KK
OFF = 524288
DD = 10 ** 6


# ---------- mirror of the Lean computation ----------
def adiff(a, b):
    return abs(a - b)


def d2(x, y, u, v):
    return (x - u) ** 2 + (y - v) ** 2


def isq_lean(n):
    # mirror of isqStart + Newton (result equals isqrt when correct; verified by isIsq)
    if n < 2 ** 64:
        if n < 2 ** 32:
            x = 256 if n < 2 ** 16 else 65536
        else:
            x = 16777216 if n < 2 ** 48 else 4294967296
    else:
        if n < 2 ** 80:
            x = 281474976710656 if n < 2 ** 96 else 1099511627776
        else:
            x = 2 ** 64
    # NB: the Lean code checks n < 2^96 inside the n >= 2^64 branch first, mirror exactly
    for _ in range(64):
        y = (x + (n // x if x else 0)) >> 1
        if y < x:
            x = y
        else:
            break
    return x


def isq_exact_start(n):
    if n < 18446744073709551616:
        if n < 4294967296:
            return 256 if n < 65536 else 65536
        return 16777216 if n < 281474976710656 else 4294967296
    if n < 1208925819614629174706176:
        return 281474976710656 if n < 79228162514264337593543950336 else 1099511627776
    return 18446744073709551616


def isq(n):
    x = isq_exact_start(n)
    for _ in range(64):
        y = (x + (n // x if x != 0 else 0)) >> 1
        if y < x:
            x = y
        else:
            break
    return x


def is_isq(k, n):
    return k * k <= n < (k + 1) * (k + 1)


def cc_cands(s, t):
    L = d2(s[0], s[1], t[0], t[1])
    if not (L <= FR2 and 0 < L):
        return []
    N = ((FR2 - L) * K2) // L
    k = isq(N)
    if not is_isq(k, N):
        return [(0, 0)]
    bx = (s[0] + t[0]) * KK
    by = (s[1] + t[1]) * KK
    ax = adiff(t[0], s[0]) * k
    ay = adiff(t[1], s[1]) * k
    A = max(bx - ay, 0) // TK
    B = (bx + ay) // TK
    C = max(by - ax, 0) // TK
    E = (by + ax) // TK
    if (s[0] <= t[0]) != (s[1] <= t[1]):
        return [(A, C), (B, E)]
    return [(A, E), (B, C)]


def vl_cand(a, w):
    e1 = adiff(a, w[0]) ** 2
    if e1 > R2:
        return []
    t = isq(R2 - e1)
    if not is_isq(t, R2 - e1):
        return [(0, 0)]
    return [(a, w[1] + t)]


def hl_cand(b, w):
    e1 = adiff(b, w[1]) ** 2
    if e1 > R2:
        return []
    t = isq(R2 - e1)
    if not is_isq(t, R2 - e1):
        return [(0, 0)]
    return [(w[0] + t, b)]


def bis_ok(cx2, cy2, r4, s, t):
    dot = (cx2 - s[0] - t[0]) * (t[0] - s[0]) + (cy2 - s[1] - t[1]) * (t[1] - s[1])
    return dot * dot <= r4 * d2(s[0], s[1], t[0], t[1])


def pair_cands(A, cx2, cy2, r4):
    out = []
    for i, s in enumerate(A):
        for t in A[i + 1:]:
            if bis_ok(cx2, cy2, r4, s, t):
                out.extend(cc_cands(s, t))
    return out


def cell_cands(A, XS, YS, cx2, cy2, r4):
    out = [(a, b) for a in XS for b in YS]
    for a in XS:
        for w in A:
            out.extend(vl_cand(a, w))
    for b in YS:
        for w in A:
            out.extend(hl_cand(b, w))
    out.extend((w[0] + RR, w[1]) for w in A)
    out.extend(pair_cands(A, cx2, cy2, r4))
    return out


def gapN(a, b0, b1):
    return max(a - b1, 0) + max(b0 - a, 0)


def annulus(q, w):
    x0, x1, y0, y1 = q
    return (gapN(w[0], x0, x1) ** 2 + gapN(w[1], y0, y1) ** 2 <= RHO2 and
            RLO2 <= max(adiff(w[0], x0), adiff(w[0], x1)) ** 2 + max(adiff(w[1], y0), adiff(w[1], y1)) ** 2)


def in_cell(q, X, Y):
    return q[0] <= X < q[1] and q[2] <= Y < q[3]


def ancX(i):
    return OFF + (i // 3) * 500000


def ancY(i):
    return OFF + (i % 3) * 500000


class Inst:
    pass


def make_inst(name):
    base = pl.instance(name)
    I = Inst()
    I.name = name
    I.Wraw = base["P"]
    I.W = [(x + OFF, y + OFF) for x, y in base["P"]]
    ex0, ex1, ey0, ey1 = base["ebox"]
    I.ebox = (ex0 + OFF, ex1 + OFF, ey0 + OFF, ey1 + OFF)
    I.inQ = base["anchors_in_Q"]
    I.XS = [a + OFF for a in base["X"]]
    I.YS = [b + OFF for b in base["Y"]]
    I.lay = []
    for lay in base["B"]:
        L = []
        for lo, hi, bot, top in lay:
            act = lambda v: v + OFF if 0 < v < DD else 0
            L.append((act(lo), act(hi), act(bot), act(top)))
        I.lay.append(L)
    I.n = len(I.W)
    return I


def elig_groups(I, X, Y):
    if I.inQ and not (OFF <= X + 2 and X <= OFF + DD + 2 and OFF <= Y + 2 and Y <= OFF + DD + 2):
        return []
    g = [i for i in range(9) if d2(X, Y, ancX(i), ancY(i)) <= RHO2]
    ex0, ex1, ey0, ey1 = I.ebox
    if ex0 <= X + 2 and X <= ex1 + 2 and ey0 <= Y + 2 and Y <= ey1 + 2:
        g.append(9)
    return g


def elig_mask(I, X, Y):
    return sum(1 << g for g in elig_groups(I, X, Y))


def flagT(bx, X, Y):
    lo, hi, bot, top = bx
    return ((0 < lo and X <= lo + 2) or (0 < hi and hi <= X + 2) or
            (0 < bot and Y <= bot + 2) or (0 < top and top <= Y + 2))


def mask_of(I, X, Y, g):
    m = 0
    for j, (wx, wy) in enumerate(I.W):
        if d2(X, Y, wx, wy) <= RHO2:
            m |= 1 << j
    for k, L in enumerate(I.lay):
        if flagT(L[g], X, Y):
            m |= 1 << (I.n + k)
    return m


def near_masks(I, C):
    """exact witness masks (bits j < n) of the points C, vectorised"""
    import numpy as np
    if not C:
        return []
    Wa = np.array(I.W, dtype=np.int64)
    Ca = np.array(C, dtype=np.int64)
    out = []
    n = len(I.W)
    for a0 in range(0, len(C), 2048):
        blk = Ca[a0:a0 + 2048]
        near = ((blk[:, None, 0] - Wa[None, :, 0]) ** 2 + (blk[:, None, 1] - Wa[None, :, 1]) ** 2) <= RHO2
        nb = (n + 63) // 64 * 64
        pad = np.zeros((near.shape[0], nb), dtype=bool)
        pad[:, :n] = near
        packed = np.packbits(pad, axis=1, bitorder="little")
        for r in range(near.shape[0]):
            out.append(int.from_bytes(packed[r].tobytes(), "little"))
    return out


# ---------- grid ----------
def grid(I, G):
    lo = OFF - RR - 8
    hi = OFF + DD + RR + 8
    if I.inQ:
        lo = OFF - 8
        hi = OFF + DD + 8
    step = (hi - lo + G - 1) // G
    xs = [lo + k * step for k in range(G + 1)]
    return xs


# ---------- pruning with dominators ----------
def prune_dom(items):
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


# ---------- MT trie (LSB-first) ----------
def mt_build(lst):
    if len(lst) == 0:
        return ("e",)
    if len(lst) == 1:
        return ("lf", lst[0])
    return ("nd", mt_build(lst[0::2]), mt_build(lst[1::2]))


def mt_lean(t):
    if t[0] == "e":
        return "MT.e"
    if t[0] == "lf":
        return f"(MT.lf {t[1]})"
    return f"(MT.nd {mt_lean(t[1])} {mt_lean(t[2])})"


# ---------- quadtree ----------
def qt_build(items):
    # items: list of (j, X, Y)
    if len(items) <= 4:
        return ("lf", items)
    xs = [it[1] for it in items]; ys = [it[2] for it in items]
    bb = (min(xs), max(xs), min(ys), max(ys))
    if bb[1] - bb[0] >= bb[3] - bb[2]:
        items = sorted(items, key=lambda it: (it[1], it[2]))
    else:
        items = sorted(items, key=lambda it: (it[2], it[1]))
    h = len(items) // 2
    bits = 0
    for it in items:
        bits |= 1 << it[0]
    return ("nd", bb, bits, qt_build(items[:h]), qt_build(items[h:]))


def qt_lean(t):
    if t[0] == "lf":
        return "(QT.lf [" + ", ".join(f"({j}, {x}, {y})" for j, x, y in t[1]) + "])"
    bb = t[1]
    return f"(QT.nd ⟨{bb[0]}, {bb[1]}, {bb[2]}, {bb[3]}⟩ {t[2]} {qt_lean(t[3])} {qt_lean(t[4])})"


# ---------- CSP mirror ----------
def orL(ms):
    u = 0
    for m in ms:
        u |= m
    return u


def andL(full, ms):
    a = full
    for m in ms:
        a &= m
    return a


def refute(full, doms, js_out, depth=0):
    """mirror of Lean `refute`; appends branching requirements to js_out (preorder)."""
    while True:
        if any(len(d) == 0 for d in doms):
            return True
        U = [orL(d) for d in doms]
        if orL(U) & full != full:
            return True
        F = []
        for i in range(len(U)):
            oth = 0
            for i2, u in enumerate(U):
                if i2 != i:
                    oth |= u
            F.append(U[i] ^ (U[i] & oth))
        if any((andL(full, doms[i]) & F[i]) != F[i] for i in range(len(doms))):
            doms = [[m for m in doms[i] if m & F[i] == F[i]] for i in range(len(doms))]
            continue
        # choose branching requirement: fewest supporting groups, then smallest total restricted size
        best = None
        bscore = None
        I = [andL(full, d) for d in doms]
        guar = 0
        for it in I:
            guar |= it
        todo = full & ~guar
        if todo == 0:
            # every requirement is guaranteed by some group: feasible
            return False
        b = todo
        while b:
            low = b & -b
            b -= low
            j = low.bit_length() - 1
            opts = [(i, sum(1 for m in doms[i] if (m >> j) & 1)) for i in range(len(doms)) if (U[i] >> j) & 1]
            sc = (len(opts), sum(1000000 * c // len(doms[i]) for i, c in opts))
            if bscore is None or sc < bscore:
                bscore = sc
                best = j
        j = best
        js_out.append(j)
        for i in range(len(doms)):
            if (U[i] >> j) & 1:
                nd = list(doms)
                nd[i] = [m for m in doms[i] if (m >> j) & 1]
                if not refute(full, nd, js_out, depth + 1):
                    return False
        return True


def choose_branch(full, doms, U):
    """branching requirement: fewest supporting groups, then smallest total restricted size"""
    best = None
    bscore = None
    b = full
    I = [andL(full, d) for d in doms]
    guar = 0
    for it in I:
        guar |= it
    todo = full & ~guar
    if todo == 0:
        return None
    b = todo
    while b:
        low = b & -b
        b -= low
        j = low.bit_length() - 1
        opts = [(i, sum(1 for m in doms[i] if (m >> j) & 1)) for i in range(len(doms)) if (U[i] >> j) & 1]
        sc = (len(opts), sum(1000000 * c // len(doms[i]) for i, c in opts))
        if bscore is None or sc < bscore:
            bscore = sc
            best = j
    return best


def forced(full, U):
    F = []
    for i in range(len(U)):
        oth = 0
        for i2, u in enumerate(U):
            if i2 != i:
                oth |= u
        F.append(U[i] ^ (U[i] & oth))
    return F


def refute_c(full, doms, js_out, cnt):
    """`refute` mirror with a cost estimate (mask visits) accumulated in cnt[0]."""
    while True:
        N = sum(len(d) for d in doms)
        if any(len(d) == 0 for d in doms):
            return True
        cnt[0] += N
        U = [orL(d) for d in doms]
        if orL(U) & full != full:
            return True
        F = forced(full, U)
        cnt[0] += N
        if any((andL(full, doms[i]) & F[i]) != F[i] for i in range(len(doms))):
            cnt[0] += N
            doms = [[m for m in doms[i] if m & F[i] == F[i]] for i in range(len(doms))]
            continue
        j = choose_branch(full, doms, U)
        if j is None:
            return False
        js_out.append(j)
        for i in range(len(doms)):
            if (U[i] >> j) & 1:
                cnt[0] += len(doms[i])
                nd = list(doms)
                nd[i] = [m for m in doms[i] if (m >> j) & 1]
                if not refute_c(full, nd, js_out, cnt):
                    return False
        return True


def build_tree(full, doms, R):
    """the `refuteC` search tree from state (doms, R); each node records its own kernel cost
    estimate (mask visits), its requirement vector and its subtree cost."""
    node = {"R": list(R), "kids": [], "kind": "leaf", "j": None}
    N = sum(len(d) for d in doms)
    own = 1
    if not any(len(d) == 0 for d in doms):
        own += N
        U = [orL(d) for d in doms]
        if orL(U) & full == full:
            F = forced(full, U)
            own += N
            if any((andL(full, doms[i]) & F[i]) != F[i] for i in range(len(doms))):
                own += N
                nd = [[m for m in doms[i] if m & F[i] == F[i]] for i in range(len(doms))]
                node["kind"] = "prop"
                node["kids"].append(build_tree(full, nd, [R[i] | F[i] for i in range(len(doms))]))
            else:
                j = choose_branch(full, doms, U)
                assert j is not None, "relaxation feasible?!"
                node["kind"] = "br"
                node["j"] = j
                for i in range(len(doms)):
                    if (U[i] >> j) & 1:
                        own += len(doms[i])
                        nd = list(doms)
                        nd[i] = [m for m in doms[i] if (m >> j) & 1]
                        R2 = list(R)
                        R2[i] = R[i] | (1 << j)
                        node["kids"].append(build_tree(full, nd, R2))
    node["own"] = own
    node["sub"] = own + sum(k["sub"] for k in node["kids"])
    return node


def chunk_tree(root, B, OVH):
    """partition the tree into chunks (connected, preorder-closed up to cuts) of cost <= B;
    returns chunks in creation order (a chunk's sub-chunks are created after it)."""
    chunks = []

    def new_chunk(node):
        c = {"R": node["R"], "js": [], "cuts": [], "cost": OVH, "Rs": set()}
        cid = len(chunks)
        chunks.append(c)
        walk(node, c)
        return cid

    def walk(node, c):
        c["cost"] += node["own"]
        c["Rs"].add(tuple(node["R"]))
        if node["kind"] == "br":
            c["js"].append(node["j"])
        for k in node["kids"]:
            if c["cost"] + k["sub"] <= B:
                walk(k, c)
            elif k["sub"] + OVH <= B or c["cost"] + k["own"] > B:
                c["cuts"].append(new_chunk(k))
            else:
                walk(k, c)

    new_chunk(root)
    for c in chunks:
        cutRs = {tuple(chunks[k]["R"]) for k in c["cuts"]}
        assert not (cutRs & c["Rs"]), "requirement vector collision inside a chunk"
    return chunks


# ---------- Lean emission helpers ----------
def lean_list_nat(xs, per_line=8):
    if not xs:
        return "[]"
    lines = []
    for a in range(0, len(xs), per_line):
        lines.append(", ".join(str(x) for x in xs[a:a + per_line]))
    return "[\n  " + ",\n  ".join(lines) + "]"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("name")
    ap.add_argument("out")
    ap.add_argument("--grid", type=int, default=8)
    ap.add_argument("--prefix", default=None)
    ap.add_argument("--maxcells", type=int, default=10 ** 9)
    ap.add_argument("--segment", type=int, default=0, help="cut budget (mask visits); 0 = single refutation")
    ap.add_argument("--cache", default=None, help="pickle of (cell_data, M, DOM) to reuse")
    a = ap.parse_args()
    t0 = time.time()
    I = make_inst(a.name)
    pre = a.prefix or {"corner": "G1", "side": "G2", "complement": "G3"}[a.name]
    xs = grid(I, a.grid)
    cells = [(xs[i], xs[i + 1], xs[j], xs[j + 1]) for i in range(a.grid) for j in range(a.grid)]
    import pickle, os
    if a.cache and os.path.exists(a.cache):
        with open(a.cache, "rb") as fh:
            cell_data, M, DOM = pickle.load(fh)
        print("loaded cache", a.cache, flush=True)
    else:
        # pass 1: all incidences, masks
        cell_data = []
        allm = [dict() for _ in range(10)]
        ncand = 0
        for q in cells:
            h = isqrt((q[1] - q[0]) ** 2 + (q[3] - q[2]) ** 2)
            if h * h < (q[1] - q[0]) ** 2 + (q[3] - q[2]) ** 2:
                h += 1
            r4 = (h + 6) ** 2
            A = [w for w in I.W if annulus(q, w)]
            XS = [x for x in I.XS if q[0] <= x < q[1]]
            YS = [y for y in I.YS if q[2] <= y < q[3]]
            CC = cell_cands(A, XS, YS, q[0] + q[1], q[2] + q[3], r4)
            ncand += len(CC)
            assert all(X != 0 for X, Y in CC), "isqrt verification failure in mirror"
            C = [(X, Y) for (X, Y) in CC if in_cell(q, X, Y)]
            incs = []
            wm = near_masks(I, C)
            for l, (X, Y) in enumerate(C):
                for g in elig_groups(I, X, Y):
                    m = wm[l]
                    for k, L in enumerate(I.lay):
                        if flagT(L[g], X, Y):
                            m |= 1 << (I.n + k)
                    incs.append((l, g, m))
                    allm[g][m] = 1
            cell_data.append((q, h, len(A), len(CC), incs))
        print(f"cells {len(cells)} computed candidates {ncand} incidences {sum(len(c[4]) for c in cell_data)} "
              f"{time.time()-t0:.1f}s", flush=True)
        from multiprocessing import get_context
        with get_context("fork").Pool(10) as pool:
            res = pool.map(prune_dom, [list(allm[g].keys()) for g in range(10)], chunksize=1)
        M = [r[0] for r in res]
        DOM = [r[1] for r in res]
        print("pruned", [len(m) for m in M], sum(len(m) for m in M), f"{time.time()-t0:.1f}s", flush=True)
        if a.cache:
            with open(a.cache, "wb") as fh:
                pickle.dump((cell_data, M, DOM), fh)
    nreq = I.n + len(I.lay)
    full = (1 << nreq) - 1
    js = []
    cuts = []
    jsT = []
    if a.segment > 0:
        sys.setrecursionlimit(100000)
        N0 = sum(len(m) for m in M)
        tree = build_tree(full, [list(m) for m in M], [0] * 10)
        cuts = chunk_tree(tree, a.segment, 2 * N0)
        print("chunked: tree cost", tree["sub"], "chunks", len(cuts), "max", max(c["cost"] for c in cuts),
              "total", sum(c["cost"] for c in cuts), f"{time.time()-t0:.1f}s", flush=True)
    else:
        ok = refute(full, [list(m) for m in M], js)
        assert ok, "relaxation feasible?!"
        print("refutation branch nodes", len(js), f"{time.time()-t0:.1f}s", flush=True)
    # emit
    G = a.grid
    lo = xs[0]
    st = xs[1] - xs[0]
    nch = (I.n + 46) // 47
    L = len(I.lay)
    out = []
    out.append(f"/-! Generated by generators/emit.py ({a.name}, grid {a.grid}); untrusted data checked by the kernel. -/\n")
    out.append("set_option Elab.async false\n")
    out.append("namespace P10Cert\n")
    out.append(f"noncomputable def {pre}W : List (ℕ × ℕ) := [" + ", ".join(f"({x}, {y})" for x, y in I.W) + "]\n")
    out.append(f"def {pre}XS : List ℕ := {lean_list_nat(I.XS, 20)}\n")
    out.append(f"def {pre}YS : List ℕ := {lean_list_nat(I.YS, 20)}\n")
    ex = I.ebox
    layref = "layN" if L > 0 else "[]"
    out.append(f"noncomputable def {pre} : Inst := ⟨{pre}W, {ex[0]}, {ex[1]}, {ex[2]}, {ex[3]}, "
               f"{'true' if I.inQ else 'false'}, {pre}XS, {pre}YS, {L}, {layref}⟩\n")
    if L > 0:
        lay_s = "[" + ", ".join("[" + ", ".join(f"({b[0]}, {b[1]}, {b[2]}, {b[3]})" for b in Lb) + "]" for Lb in I.lay) + "]"
        out.append(f"theorem {pre}lay_eq : layN = {lay_s} := by decide +kernel\n")
    for g in range(10):
        out.append(f"noncomputable def {pre}M{g} : MT := {mt_lean(mt_build(M[g]))}\n")
    out.append(f"noncomputable def {pre}tabs : List MT := [" + ", ".join(f"{pre}M{g}" for g in range(10)) + "]\n")
    WX = sum(x << (48 * j) for j, (x, y) in enumerate(I.W))
    WY = sum(y << (48 * j) for j, (x, y) in enumerate(I.W))
    WS = sum((x * x + y * y) << (48 * j) for j, (x, y) in enumerate(I.W))
    ONES = sum(1 << (48 * j) for j in range(I.n))
    HI = ONES << 47
    out.append(f"def {pre}P : WPack := ⟨{WX}, {WY}, {WS}, {ONES}, {HI}⟩\n")
    out.append(f"theorem {pre}P_eq : {pre}P = packOf {pre}.W := by decide +kernel\n")
    out.append(f"theorem {pre}ok : InstOK {pre} {I.n} {nch} {pre}tabs :=\n"
               f"  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,\n"
               f"   by decide +kernel, by decide +kernel, by decide +kernel, layChk_spec _ (by decide +kernel)⟩\n")
    out.append(f"theorem {pre}grid : GridOK {pre} {lo} {st} {G} := by decide +kernel\n")
    for ci, (q, h, nA, nC, incs) in enumerate(cell_data[:a.maxcells]):
        ii, jj = ci // G, ci % G
        assert q == (lo + ii * st, lo + (ii + 1) * st, lo + jj * st, lo + (jj + 1) * st)
        ents = {}
        for (l, g, m) in incs:
            ents.setdefault((g, DOM[g][m]), []).append(l)
        es = "[" + ", ".join(f"({g}, {c}, [{', '.join(map(str, ls))}])" for (g, c), ls in sorted(ents.items())) + "]"
        out.append(f"noncomputable def {pre}e_{ii}_{jj} : List (ℕ × ℕ × List ℕ) := {es}\n")
        out.append(f"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 4000000 in\n"
                   f"theorem {pre}c_{ii}_{jj} : cellOK {pre} {I.n} {nch} {pre}tabs {pre}P (cellAt {lo} {st} {ii} {jj}) {h} {pre}e_{ii}_{jj} = true := by\n"
                   f"  decide +kernel\n")
    for ii in range(G):
        cases = ", ".join(f"⟨_, _, {pre}c_{ii}_{jj}⟩" for jj in range(G))
        out.append(f"theorem {pre}row_{ii} : ∀ j < {G}, ∃ h ents,\n"
                   f"    cellOK {pre} {I.n} {nch} {pre}tabs {pre}P (cellAt {lo} {st} {ii} j) h ents = true := by\n"
                   f"  intro j hj\n  interval_cases j\n  exacts [{cases}]\n")
    rows = ", ".join(f"{pre}row_{ii}" for ii in range(G))
    out.append(f"theorem {pre}cells : ∀ i < {G}, ∀ j < {G}, ∃ h ents,\n"
               f"    cellOK {pre} {I.n} {nch} {pre}tabs (packOf {pre}.W) (cellAt {lo} {st} i j) h ents = true := by\n"
               f"  rw [← {pre}P_eq]\n  intro i hi\n  interval_cases i\n  exacts [{rows}]\n")
    FULL = f"(2 ^ ({I.n} + {pre}.lay.length) - 1)"
    DOMS = f"({pre}tabs.map MT.leaves)"
    if a.segment > 0:
        DOMS = f"(tabDoms {pre}tabs)"
        for k in reversed(range(len(cuts))):
            c = cuts[k]
            out.append(f"def {pre}R_{k} : List ℕ := [{', '.join(map(str, c['R']))}]\n")
            out.append(f"def {pre}j_{k} : List ℕ := {lean_list_nat(c['js'], 40)}\n")
            out.append(f"def {pre}u_{k} : List (List ℕ) := [{', '.join(f'{pre}R_{q}' for q in c['cuts'])}]\n")
            out.append(f"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 4000000 in\n"
                       f"theorem {pre}k_{k} : (refuteC {FULL} {pre}u_{k} 1000000 (filtDoms {DOMS} {pre}R_{k}) {pre}R_{k} {pre}j_{k}).1 = true := by\n"
                       f"  decide +kernel\n")
            chain = "fun _ h => absurd h List.not_mem_nil"
            for q in reversed(c["cuts"]):
                chain = f"List.forall_mem_cons.mpr ⟨{pre}cut_{q}, {chain}⟩"
            out.append(f"theorem {pre}cut_{k} : ¬ Feas {FULL} (filtDoms {DOMS} {pre}R_{k}) :=\n"
                       f"  chunk_sound _ _ {pre}u_{k} (by unfold {pre}u_{k}; exact {chain}) 1000000 {pre}R_{k} {pre}j_{k}\n"
                       f"    (by decide +kernel) {pre}k_{k}\n")
        out.append(f"theorem {pre}csp : ¬ Feas {FULL} {DOMS} :=\n"
                   f"  csp_of_root _ _ {pre}R_0 (by decide +kernel) {pre}cut_0\n")
    else:
        out.append(f"noncomputable def {pre}js : List ℕ := {lean_list_nat(js, 40)}\n")
        out.append(f"set_option maxRecDepth 100000 in\n"
                   f"theorem {pre}csp : (refute {FULL} 1000000 {DOMS} {pre}js).1 = true := by\n"
                   f"  decide +kernel\n")
    out.append(f"/-- **Exclusion theorem for instance `{pre}`** ({a.name}). -/\n"
               f"theorem {pre}excl : ¬ ∃ Z : ℕ → P10Optimality.Point, (∀ g < 10, GroupReg {pre} g (Z g)) ∧\n"
               f"    (∀ j < {I.n}, ∃ g < 10, P10Optimality.sqDist (Z g) (wpt {pre} j) ≤ RRr ^ 2) ∧\n"
               f"    (∀ k < {pre}.lay.length, ∃ g < 10, Viol (bxOf {pre} k g) (Z g)) :=\n" +
               (f"  inst_soundF {pre} {I.n} {nch} {pre}tabs {lo} {st} {G} {pre}ok {pre}grid {pre}cells {pre}csp\n" if a.segment > 0 else
                  f"  inst_sound {pre} {I.n} {nch} {pre}tabs {lo} {st} {G} {pre}ok {pre}grid {pre}cells 1000000 {pre}js {pre}csp\n"))
    out.append("end P10Cert\n")
    Path(a.out).write_text("".join(out))
    print("wrote", a.out, sum(len(s) for s in out), "bytes", f"{time.time()-t0:.1f}s", flush=True)
    # cell stats
    st = sorted(((len(c[4]), c[2], c[3]) for c in cell_data), reverse=True)[:5]
    print("largest cells (incidences, annulus, computed cands):", st)


if __name__ == "__main__":
    main()
