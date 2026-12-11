# Finite nonattainment for p = 10

Pawel Kalczynski, Zvi Drezner, and Jack Brimberg

## Result and proof dependencies

Let \(Q=[0,1]^2\). The theorem
`P10Optimality.exact_p10_global_optimality` in `P10Main.lean`
establishes that the least feasible continuous covering radius is
\(r=(4\sqrt3-3)/18\). The argument below proves that every finite
\(V\subseteq Q\) has a ten-center covering of radius strictly below \(r\).
Together these establish unconditional finite nonattainment.
The perturbation argument is analytical, not a Lean theorem.

This presentation uses Section 1 of the preserved
[proof notes](handoff/p10_lean_handoff/reference/p10_nonattainment_verified/proof_notes.md)
and its [final audit](handoff/p10_lean_handoff/reference/p10_nonattainment_verified/FINAL_AUDIT.md).
No computational global-exclusion certificate is needed for this argument
once the Lean global optimum has been established.

## Exact configuration and critical set

Set \(a=(3-\sqrt3)/9\), \(b=1/6\). Direct algebra gives
\(r^2=a^2+b^2\) and \(2a+r=1/2\), with \(a,b,r>0\).
Use the centers
\[
D_i=((2i+1)/6,a),\quad U_i=((2i+1)/6,1-a)
\quad(i=0,1,2),
\qquad H_j=(j/3,1/2)\quad(j=0,1,2,3).
\]

In the lower half of the square, partition the horizontal coordinate at
multiples of \(b\). The horizontal distances to the nearest bottom and
middle centers are \(t\) and \(b-t\), in either order, for some
\(0\le t\le b\). Put \(h(t)=\sqrt{r^2-t^2}\). Then
\(h(t)\ge a\), and the two half-chords sum to
\(h(t)+h(b-t)\ge r+a=1/2-a\).
The inequality is strict for \(0<t<b\), by strict concavity of \(h\)
on \([0,b]\). Thus the two vertical disk intervals cover the lower half:
the bottom interval reaches the bottom edge, the middle interval reaches
the midline, and they meet or overlap. Reflection proves coverage of \(Q\).

Away from the endpoints of the horizontal subintervals, the bottom
interval reaches strictly below the bottom edge and the two intervals
overlap strictly. Every point in the lower half therefore has strict
coverage there. At an endpoint, the only possible failures of strict
coverage are at the bottom edge when the bottom distance is \(b\), or
at the common vertical interval endpoint. Accordingly every critical
point (a point whose nearest-center distance is exactly \(r\)) belongs
to the following list or its reflection \(y\mapsto1-y\):
\[
 B_j=(j/3,0),\quad L_j=(j/3,2a)\quad(j=0,1,2,3),
 \qquad M_i=((2i+1)/6,1/2-a)\quad(i=0,1,2).
\]
It suffices to consider this containing list; no assertion of exact
critical-set equality is needed for the perturbation argument.

## Strict improvement

Assign the following displacement vectors to the ten centers, in
left-to-right order within each row:

| Row | Vectors |
|---|---|
| Bottom \(D_0,D_1,D_2\) | \((-1,0),(0,-1),(1,0)\) |
| Middle \(H_0,H_1,H_2,H_3\) | \((0,1),(0,-1),(0,-1),(0,1)\) |
| Top \(U_0,U_1,U_2\) | \((0,1),(0,-1),(0,1)\) |

The following table identifies a center \(f\) for each listed point \(w\)
and the positive scalar product \((w-f)\cdot u_f\).
Primes denote reflection in the horizontal midline.

| Points in index order | Selected centers in index order | Scalar products |
|---|---|---|
| \(B_0,B_1,B_2,B_3\) | \(D_0,D_1,D_1,D_2\) | \(b,a,a,b\) |
| \(L_0,L_1,L_2,L_3\) | \(D_0,H_1,H_2,D_2\) | \(b,r,r,b\) |
| \(M_0,M_1,M_2\) | \(H_1,H_1,H_2\) | \(a,a,a\) |
| \(B'_0,B'_1,B'_2,B'_3\) | \(U_0,U_0,U_2,U_2\) | \(a,a,a,a\) |
| \(L'_0,L'_1,L'_2,L'_3\) | \(H_0,U_1,U_1,H_3\) | \(r,a,a,r\) |
| \(M'_0,M'_1,M'_2\) | \(H_0,U_1,H_3\) | \(a,r,a\) |

Each selected center is at distance \(r\), by \(r^2=a^2+b^2\)
and \(1/2-2a=r\). All vectors have unit norm. Hence at each listed
point the squared distance after moving its selected center by
\(\epsilon u_f\) is
\[
r^2-2\epsilon (w-f)\cdot u_f+\epsilon^2<r^2
\]
for all sufficiently small positive \(\epsilon\).
All centers stay in \(Q\) for sufficiently small \(\epsilon>0\).

For a fixed finite \(V\subseteq Q\), each point not in the critical set
has strict coverage at \(\epsilon=0\). Continuity preserves that
inequality for sufficiently small \(\epsilon>0\). Taking the minimum
of finitely many positive bounds yields a common positive
\(\epsilon\) for which every point of \(V\) is covered at distance
strictly below \(r\). The maximum over \(V\) is then strictly below
\(r\). The empty set has radius zero by convention.
Projection onto \(Q\) cannot increase distances to any point in \(Q\);
therefore the same optimal-radius comparison applies to unrestricted
planar facility locations.

This completes the nonattainment proof conditional on the global
optimum, which is supplied by the authoritative Lean theorem.

## Reproducing the older alternative computer-assisted global proof

The original witness, verifier, boundary certificates and historical
audit are retained unchanged under
`handoff/p10_lean_handoff/reference/p10_nonattainment_verified/`.
The older README and proof notes record their original pre-completion
status; `FINAL_AUDIT.md` records the subsequent successful result.
To recheck the saved certificate (not to regenerate witnesses), run
from the repository root on Linux with Python 3.10 or later:

```bash
(
    set -euo pipefail
    unset PYTHONOPTIMIZE
    cd handoff/p10_lean_handoff/reference/p10_nonattainment_verified
    echo 'c080a9a9c576a8ebaf9979f9fe9354d12a4eaed170617f69a564a88457e6601a  results/witness.txt' | sha256sum -c -
    CPU_CORES=8 python3 verify.py results/witness.txt
    cd previous_boundary_certificates
    python3 p10_classIII/verify_classIII.py
    python3 p10_classII/verify_classII.py
)
```

All three commands must exit successfully and report their respective
PASS messages. These programs use exact integer and rational arithmetic;
NumPy and the original discovery stack are not needed. The full saved
certificate check can be computationally expensive. It is optional for
the Lean-plus-analytical proof given above.
