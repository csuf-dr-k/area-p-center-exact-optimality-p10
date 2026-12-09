# Final audit: p=10 non-attainment for the unit square

## Result
Let Q=[0,1]^2 and rho_p(S)=min_{c_1,...,c_p in Q} max_{w in S} min_i ||w-c_i|| (for nonempty compact S).
The computer-assisted proof establishes
rho_10(Q)=(4 sqrt(3)-3)/18 = 0.2182335127930838...,
and rho_10(W)<rho_10(Q) for every nonempty finite W subset Q.
For the empty set the result holds with the convention rho_10(empty)=0.
Projection onto Q allows the same statements for unrestricted planar centers.

## Evidence provenance
Original deployment is preserved unchanged, including the formerly conditional
proof_notes.md. The final witness and logs are in results/. The host supervisor
log and status are at the archive's project root. All 11 entries in the returned
results/sha256_*.txt manifest were checked against the original deployed files
and returned witness, with all hashes matching.

Final witness SHA256:
c080a9a9c576a8ebaf9979f9fe9354d12a4eaed170617f69a564a88457e6601a

Discovery and independent standard-library verifier both reported infeasibility:
1333 witnesses, 18 profiles, 937362 candidate centers, 36828 nondominated masks
in ten groups, 805 search nodes. The boundary verifiers reported infeasibility
with 209 and 349 witnesses and 29 and 67 nodes respectively. Supervisor exit
code 0, elapsed 4434.444 seconds, Python 3.14.10, eight CPU workers.

## Mathematical and source audit
1. The exact upper bound and perturbation in proof_notes.md Section 1 are valid.
   In particular, let b=1/6, a=(3-sqrt(3))/9 and r=(4sqrt(3)-3)/18.
   The nearest bottom and middle center horizontal distances sum to b.
   The vertical half-chords meet because their sum is at least a+r=1/2-a;
   strict concavity ensures strict overlap except at multiples of b.
   The only active points are the 11 lower-half points listed there and their
   11 reflections. The listed perturbation stays in Q and improves at least
   one incident center strictly at every active point. Finite-set slack then
   gives a common positive perturbation and a strict radius reduction.
2. At any radius s<r, the nine anchor disks are distinct (2s<1/2).
   They cannot meet the other parallel anchor lines. The extra center E lies
   in the interior square (Rbar,1-Rbar)^2 by the two boundary certificates;
   the two excluded rectangles cover a side strip up to square symmetries.
   Reflections put E in the closed reduced quadrant [Rbar,1/2]^2.
3. Each three-disk outer row covers its unit boundary side. Consecutive
   boundary intervals overlap, since the middle anchor separates the
   nonadjacent intervals and each anchor is covered only by its assigned
   disk within the row. The consecutive-disk lens lies strictly between
   the two adjacent vertical anchor lines (convexity and grid exclusion).
   Its upper circle intersection is in Q: the midpoint of the centers has
   nonnegative height and the upper intersection is at least that high.
   All bottom disks lie below y=1/2. The third bottom disk is excluded from
   that vertical strip. At a non-tangent upper intersection there are nearby
   points exterior to both disks; when the intersection has height zero,
   both centers have height zero and the disks are externally tangent, so
   points just above are exterior. Tangency otherwise also has exterior
   points arbitrarily close. The top disks cannot reach this lower region.
   Closedness forces a middle disk to cover each transition point. At the
   endpoints, approach along the vertical boundary from above. The reflected
   argument establishes the upper transitions.
4. The twelve-edge triangle inequality of Section 3 is valid; horizontal
   signs telescope to 2 and vertical signs to H. Each edge retains its norm.
   For matched lower/upper transition pairs, summation with weights 1,2,2,1
   gives s+2sqrt(s^2-1/36)>=1/2 and therefore s>=r.
   Endpoint pairs share the side-anchor disk by grid exclusion and E's
   separation from the boundary.
5. The rational profile test in verify.py boxes() enforces the sufficient
   geometric condition of Section 4, with a one-unit allowance for rounding
   horizontal targets. The transposed layouts correctly exchange the two
   anchor indices and coordinate restrictions; the extra disk in the
   horizontal layout has target x=1/3, and in the vertical layout y=1/3.
   In each neighborhood the two interior pairs share their corresponding
   middle disks, since all noncorresponding disks are too far horizontally.
6. Candidate enumeration is an outer relaxation. For each true disk, select
   the witness points it covers, and, for each actually violated product
   neighborhood, select one violated coordinate inequality. Close these
   halfspaces and intersect with the allowed center box. A nonempty
   intersection with the radius-Rbar witness disks has a lexicographically
   maximal point. If it is not a rectangle corner, it is a circle-line
   intersection, circle-circle intersection, or a circle axis extreme:
   with no active rectangle constraint and exactly one active circle, an
   extreme must be that circle's rightmost point. On an active rectangle
   line, an endpoint of the feasible interval is a corner or circle-line
   intersection. Degenerate boxes obey the same interval argument. For
   boundary verifiers the anchor-associated disk has no center-box restriction
   (a further relaxation); a nonempty witness subset includes its anchor
   and ensures compactness. For the extra disk the permitted rectangle is
   explicitly included.
7. The integer isqrt formula encloses the radical to within 10^-9 before
   coordinate rounding. With coordinate differences at most 10^6, the
   representative is within 2 scaled units per coordinate and hence within
   3 in Euclidean distance. Circle-line rounding is within 1 unit.
   The radius R+3, group eligibility tests and expanded violation tests
   therefore preserve all required bits. Only rectangle lines inside Q
   are needed for violation tests, since constraints at or beyond Q's
   boundary cannot be genuinely violated by a center in Q. (Boundary
   verifier candidates need not be confined to Q, which only relaxes them.)
8. verify.py uses arbitrary-precision integers and fractions, not floating
   point, to validate input, radii and profiles, construct candidate masks,
   prune by inclusion and solve the finite CSP. A mask may be removed only
   if another mask in its own group contains it. Propagation intersects
   domains with mandatory support, rejects an unsupported requirement or
   empty domain, and branches exhaustively over all possible supporting
   groups for a requirement not guaranteed by any group. Each branch
   strictly shrinks a domain. A state where every requirement is guaranteed
   by a nonempty domain is feasible. The boundary verifiers use the equivalent
   union/intersection form of these rules. The batch explicitly unsets
   PYTHONOPTIMIZE so their assertions are enabled. No infeasible conclusion
   relies on numerical discovery, MILP, or approximate continuous coverage.
9. Suppose a covering at s<r exists. Its centers satisfy the boundary and
   symmetry restrictions. Inside any of the 18 neighborhoods the analytical
   inequality gives s>=r, a contradiction. Outside all of them, the same
   centers at the larger rational radius Rbar cover the final finite witness
   and violate every neighborhood; by the relaxation argument this would
   produce a feasible mask selection, contradicting the verified result.
   This closes the global lower bound. The exact construction and
   finite-demand perturbation complete the non-attainment theorem.

## Scope and limitations
This is a computer-assisted mathematical proof, not a purely synthetic
proof and not a Lean kernel-checked proof. The audit inspected the exact
verification source and the hash-matched existing logs; it did not rerun
the exhaustive search. The discovery and verifier implementations are
separate but share the same mathematical relaxation and branching concept.
External independent referee review is recommended before publication.
The result does not assert uniqueness of the continuous optimizer and the
1333-point witness is not an unrestricted attainment certificate.
No further extended computation is required by this proof.

## Deployment convention
From the stack directory, the actual successful host launcher was:
sudo ./run-project.sh "/home/pkalczynski/Desktop/My Research/Location/p-Center in an Area/Py/p10_global_exclusion_drks_v2" 86400 8

Use the same parent directory and substitute the new project folder for future
deployments. The archive is a proof record, not a request to rerun the experiment.
