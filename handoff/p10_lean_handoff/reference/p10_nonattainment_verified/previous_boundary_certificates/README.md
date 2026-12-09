# p=10: exact exclusion of boundary locations for the additional disk

## Claim
Let Q=[0,1]^2 and Rbar=218240/1000000. In any cover of Q by ten disks of radius at most Rbar, with centers in Q, assign nine distinct disks to the nine anchors {0,1/2,1}^2. The additional disk must have center in (Rbar,1-Rbar)^2. This does not establish unrestricted global optimality or non-attainment.

## Reproduction
Requires Python 3.10 or later, standard library only. From this directory run:

    python3 p10_classIII/verify_classIII.py
    python3 p10_classII/verify_classII.py

Each witness.txt contains scaled integer coordinates with denominator 1000000. The scripts enumerate conservative coverage patterns and use exhaustive constraint propagation. Expected outputs:

    points: 209 candidate centers: 18900 group sizes: [8, 96, 10, 90, 347, 120, 9, 111, 9, 32]
    feasible: False nodes: 29 cache: CacheInfo(hits=0, misses=29, maxsize=500000, currsize=29)
    PASS: Class III excluded at radius 218240/1000000.

    points: 349 candidate centers: 52427 group sizes: [15, 249, 14, 266, 953, 324, 18, 377, 17, 235]
    feasible: False nodes: 67 cache: CacheInfo(hits=0, misses=67, maxsize=500000, currsize=67)
    PASS: side rectangle excluded at radius 218240/1000000.

The witnesses were discovered by numerical adaptive Voronoi-point insertion. Discovery is not part of the trusted verification. No floating-point calculations or optimization solvers are used in the verification scripts.

## Soundness of candidate enumeration
For a nonempty set S of points covered by a disk, its possible centers form an intersection of closed radius-R balls around S; include the assigned anchor in S for anchor groups. For the extra disk, intersect also with the specified closed rectangle. If the intersection is nonempty, it is compact. Choose a center that maximizes x, then y among x-maximizers. It is either a circle-circle intersection, a circle-rectangle-edge intersection, a rectangle corner, or an axis-extreme point of a single circle. Indeed, if exactly one constraint is active, all other constraints are slack in a neighborhood, and the point cannot be lexicographically maximal on the active circle or edge unless it is an appropriate extreme of that circle or edge. All these candidate types are enumerated. An extra disk covering no witness points can be replaced for the relaxation by any rectangle corner. The anchor-group centers are allowed to range over the entire plane, a harmless relaxation.

The exact circle-circle intersection involves sqrt((4R^2-L)/L), where L is the squared distance between two distinct demand points. The integer square root gives lower and upper bounds of width 1/10^9 on this square root. Since coordinate differences are at most 10^6, rounding the candidate center down gives coordinate error strictly less than 2 scaled units. The circle-edge candidate rounding error is less than 1 scaled unit. Every genuinely feasible coverage pattern is therefore contained in a generated mask at radius R+3. The rectangle membership test is relaxed outward by 2 scaled units per coordinate. Removing a mask contained in another mask from the same group preserves feasibility. The enumeration may include additional patterns; infeasibility of this conservative relaxation suffices.

## Soundness of combinatorial search
Each domain consists of the remaining possible masks for its group. A demand covered by every mask in some group is guaranteed covered. A demand not in any remaining mask proves infeasibility. If an uncovered demand appears in just one group, any feasible completion must use a mask from that group covering that demand. Otherwise the search branches over every group capable of covering a selected uncovered demand, restricting that group's domain to the appropriate masks. Each branch is exhaustive and strictly restricts at least one nonempty domain; hence the finite search is complete. A state in which every demand is guaranteed covered and all domains are nonempty is feasible.

## Geometry of the exclusion
Since 2*Rbar<1/2, the nine anchors require distinct disks. If the extra center is within Rbar of a boundary side, square symmetries put it in [0,Rbar] x [0,1/2]. This is the union of the two rectangles checked by the scripts, [0,Rbar]^2 and [0,Rbar] x [Rbar,1/2]. A cover at a smaller radius would also cover the witnesses at Rbar without changing centers. Both possibilities are excluded. The result holds for any valid choice of anchor assignment.

## Status
The scripts were executed successfully on the supplied witnesses. They are ordinary Python computational certificates, not Lean-formalized proofs. The exact optimum and non-attainment for p=10 remain open at this stage.
