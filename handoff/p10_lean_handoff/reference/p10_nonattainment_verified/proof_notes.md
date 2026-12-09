# Mathematical foundation of the p=10 exclusion package

Let Q=[0,1]^2. Centers can be restricted to Q by coordinatewise projection, which never increases the distance to a point of Q. Define

    r*=(4 sqrt(3)-3)/18, a=(3-sqrt(3))/9, b=1/6.

Then r*^2=a^2+b^2 and r*+2a=1/2.

## 1. Exact upper bound and finite-demand perturbation

The ten centers are the bottom row (b,a),(1/2,a),(5/6,a), the middle row (0,1/2),(1/3,1/2),(2/3,1/2),(1,1/2), and the reflections of the bottom row about y=1/2. In a horizontal subinterval between consecutive multiples of b, the horizontal distances to the closest bottom and middle centers are t and b-t (in either order). The sum of their two vertical half-chord lengths is sqrt(r*^2-t^2)+sqrt(r*^2-(b-t)^2). It is strictly concave, has minimum a+r* at the endpoints, and is strictly greater in the interior. The bottom disks cover the bottom side, the middle disks cover y=1/2, and their vertical intervals meet or overlap because 2a+r*=1/2. Reflection proves coverage of Q.

The points at distance exactly r* from their nearest center are the following 11 in the lower half and their reflections: B_j=(j/3,0), L_j=(j/3,2a) for j=0,1,2,3; M_j=((2j+1)/6,1/2-a) for j=0,1,2. The chord argument and strict concavity show there are no others. Use these center displacement directions in row order, left to right:

    bottom: (-1,0),(0,-1),(1,0)
    middle: (0,1),(0,-1),(0,-1),(0,1)
    top:    (0,1),(0,-1),(0,1)

At every critical point an incident center has positive dot product between its displacement and the vector from center to point. In the bottom half, B_0 and B_3 use the outer bottom centers, B_1 and B_2 the central bottom center; L_0 and L_3 use the outer bottom centers, L_1 and L_2 the interior middle centers; each M_j uses an adjacent interior middle center. In the upper half, reflected B_j use the outer top centers; reflected L_0,L_3 use the outer middle centers and L_1,L_2 the central top center; reflected M_0,M_2 use the outer middle centers and M_1 the central top center. Each selected dot product is at least min(a,b)>0. The squared distance decreases strictly for all sufficiently small positive steps. All centers stay in Q for sufficiently small steps. For any finite W subset of Q, all noncritical points have positive slack at the unperturbed configuration; a sufficiently small common step preserves their strict coverage. Thus rho_10(W)<r* for every finite W. Non-attainment follows if rho_10(Q)=r* is proved.

## 2. Anchor and boundary reduction

Let Rbar=218240/1000000; r*<Rbar<11/50 and 2Rbar<1/2. The nine anchors A={0,1/2,1}^2 require nine distinct disks in a cover at radius at most Rbar. Index the assigned centers by C_ij in order i=0,1,2 and j=0,1,2. Let E be the extra center. An anchor disk cannot meet any other parallel horizontal or vertical grid line, because its diameter is less than the separation 1/2.

The two earlier exact certificates prove that E cannot belong to the Rbar-wide boundary strips, for ANY valid assignment. Hence E lies in (Rbar,1-Rbar)^2. Reflect in x=1/2 and y=1/2 independently, relabeling anchors, to put E in [Rbar,1/2]^2, a closed relaxation. This preserves a cover and its radius. There are two orientations of the local optimal configuration in this quadrant, with E near (1/3,1/2) or (1/2,1/3). The proof needs only that the certified neighborhoods cover all feasible configurations of radius below r*, not that these are the only optimizers.

## 3. Analytical lower bound on the matching neighborhoods

Consider the horizontal orientation, so the bottom and top sides are each covered by their respective three anchor disks. The middle group consists of C_01,C_11,C_21,E. On the bottom side, choose consecutive transition points B_0=(0,0), B_1,B_2,B_3=(1,0) so that disk i contains its two adjacent B points. Define L_0,L_3 as the highest points covered by the bottom group on x=0 and x=1; define L_1,L_2 as the upper circle-circle intersections of consecutive bottom disks. The three side-chord intervals form a consecutive overlapping chain because each anchor lies in its disk and no disk can cover another anchor. Consecutive disks have an intersection on the bottom side, and their intersection lies strictly between the two vertical anchor lines (by grid-line exclusion and convexity). The third bottom disk cannot meet this region. The upper intersection lies in the square, at height below 1/2, and is a limit of nearby square points outside the bottom group. The same limit argument applies to the side points L_0,L_3 by approaching from above. The top group cannot reach these points, so each L_j is covered by a middle disk. Tangency is allowed: the tangent point is the common circle intersection and is also a limit of uncovered-by-bottom points. Reflect to define the upper transition points U_j. Denote their heights by h_j,k_j respectively.

For the bottom group, the twelve edges from each center to its two B and two L points have lengths at most s (the common radius). Choose horizontal signs along each of the two paths from the left to the right side through the three centers; the signed horizontal sum is 2. Choose vertical signs from B toward centers and from centers toward L, independently of horizontal signs; the signed vertical sum is H=h_0+2h_1+2h_2+h_3. Each sign change preserves Euclidean length. Triangle inequality gives sqrt(4+H^2)<=12s, hence H<=12 sqrt(s^2-1/36). Necessarily s>=1/6 because three disks cover a unit-length side. Reflection yields k_0+2k_1+2k_2+k_3 >= 6-12 sqrt(s^2-1/36).

If each pair L_j,U_j shares a middle disk, k_j-h_j<=2s. Summing with weights (1,2,2,1) gives

    6-24 sqrt(s^2-1/36) <= 12s,
    s+2 sqrt(s^2-1/36) >= 1/2,
    s>=r*.

The endpoint pairs automatically share their respective side-midpoint disk, because E is strictly separated from the boundary and grid-line exclusion rules out the other middle disks. It remains to force the two interior pairs to share their respective middle disks.

## 4. Sharper rectangular neighborhoods

Let outer center horizontal coordinates be within o of 1/6,1/2,5/6, and let consecutive centers in each outer row have vertical differences at most 2t. Let middle center horizontal coordinates be within m of 0,1/3,2/3,1 in that order (E is the 1/3 center). Put d=1/3-2o>0. The actual horizontal separation of consecutive outer centers is at least d. Their upper or lower circle-circle intersection differs in horizontal coordinate from their midpoint by at most

    2t sqrt((11/50)^2/d^2 - 1/4).

Indeed the exact absolute horizontal offset is |delta_y| sqrt(s^2/Dc^2-1/4), where Dc is the distance between the centers. Since Dc>=d and s<11/50, this bound follows. Consequently the horizontal coordinate of each interior transition point differs from j/3 by at most o plus this offset. If

    q=1/3-o-m-11/50 > 0,
    q^2 d^2 > 4 t^2 ((11/50)^2-d^2/4),

then its horizontal distance to all noncorresponding middle centers is strictly greater than 11/50. Only the corresponding middle disk can cover it. This holds for the lower AND upper transition points, regardless of their heights. Section 3 gives s>=r*.

Each profile in the scripts defines rational product rectangles: outer horizontal targets are (166667,500000,833333)/10^6; vertical targets are 140883/10^6 (bottom) and 859117/10^6 (top). Middle horizontal targets are (0,333333,666667,1000000)/10^6 with no vertical restriction. The widths of the boxes are specified in the PROFILES table, in units 1/10^6. To account for horizontal target rounding, the exact rational condition uses o=(outer horizontal half-width+1)/10^6 and m=(middle horizontal half-width+1)/10^6. For each row, the outer vertical target is common, so consecutive vertical differences are at most twice the specified half-width. Transposition gives the vertical profiles. Both programs independently check the displayed rational inequalities for every profile. Therefore every one of the 18 product neighborhoods is analytically resolved for actual covers of Q at s<r*.

## 5. Exact finite exclusion of the complement: soundness

For a witness set W of rational points on the millionth grid containing all anchors, augment ordinary coverage masks with one bit per product neighborhood. For each disk and neighborhood, set the bit if the center violates its own rectangle. All points and all neighborhood bits must be covered for a configuration outside every neighborhood. We conservatively allow extra bits and extra covered points.

To see why finite candidate enumeration suffices, take any genuine radius-Rbar disk covering a specified subset S of W, including its assigned anchor if it has one. For every neighborhood bit it genuinely violates, select one violated rectangle halfspace (e.g. x<lo). Replace it by its closure (x<=lo), making the set larger. Intersect all selected closed halfspaces with Q and, for E, the reduced quadrant. The intersection is an axis-aligned rectangle (possibly degenerate). Intersect it with radius-Rbar disks around all points of S. If the original center existed, the resulting closed intersection is nonempty and compact. Choose a lexicographically maximal center. It is either a circle-circle intersection, circle-rectangle-edge intersection, rectangle corner, or axis-extreme point of a circle. This follows from the active constraints at the extreme point: if only one nontrivial smooth circle is active, it must be an axis extreme; if only straight constraints are active, the point is a rectangle corner. The same enumeration covers degenerate rectangles and the case S is empty. All relevant vertical/horizontal lines come from the rectangle limits, Q, and the extra-center quadrant, and are enumerated.

Scale all lengths by D=10^6. The exact radius is integer R=218240. For two distinct scaled witness points u,v let d=v-u, L=||d||^2. If L<=4R^2, their circle intersections have coordinates (u+v)/2 +/- Jd sqrt((4R^2-L)/L)/2, with J a 90-degree rotation. Using integer square root of floor((4R^2-L)*10^18/L) bounds the radical with error <10^-9. Coordinate rounding down causes error <2 integer units per coordinate because |d_x|,|d_y|<=D. The analogous circle-line intersection uses integer square root and incurs <1 coordinate unit error. Rectangle corners and axis extremes are exact. Thus each required candidate has an enumerated representative within Euclidean distance <3 integer units and coordinate distance <2 units. The enlarged radius R+3 and expanded rectangle-violation tests by 2 units include every originally covered witness and every genuinely violated neighborhood bit. The representative can also have spurious coverage or violation bits, which only relaxes the problem. Centers outside Q by more than 2 scaled units are not needed. Removing masks contained in another mask of the same group is valid because there are only positive coverage requirements. NumPy int64 calculations in discovery cannot overflow: all squared distances tested there are <=2*(D+2)^2, far below 2^63, and there are only 18 profile flags. Candidate generation uses arbitrary-precision Python integers for the radicals. Independent verification uses Python integers throughout.

The resulting finite problem has ten groups of masks. A solution selects one mask per group and covers all ordinary witness bits and all neighborhood-violation bits. Exact search propagates every requirement supported by only one group, rejects a requirement unsupported by any group, and branches over all possible supporting groups for an uncovered requirement. Any branch strictly restricts a domain; no branch is discarded except by a logically necessary failure or previously identical state. If every requirement is guaranteed by some nonempty domain, the state is feasible. Infeasibility of this enlarged problem therefore implies that no actual covering of Q at radius Rbar lies in the reduced quadrant outside all the certified neighborhoods. The floating-point Voronoi-type witness discovery is irrelevant to this implication: its sole role is to choose additional rational points.

## 6. Final logical implication (conditional on a successful new certificate)

Suppose a covering of Q by ten disks at s<r* existed. Project the centers to Q if needed. Assign nine disks to the anchors. By the two previous boundary certificates and reflection, the additional center is in the reduced quadrant. If the configuration is inside any of the 18 product neighborhoods, Section 3/4 implies s>=r*, a contradiction. Otherwise, its centers also cover every point of the final witness at Rbar, and violate every product neighborhood. Section 5 and a PASS from the independent checker exclude this, another contradiction. The construction in Section 1 then establishes rho_10(Q)=r*, and the finite-demand perturbation establishes non-attainment.

No final witness with an infeasible augmented relaxation has yet been found. This document is a mathematical plan and soundness argument, not a claim that the outstanding computational obligation is discharged. The new code has not been formalized in Lean.
