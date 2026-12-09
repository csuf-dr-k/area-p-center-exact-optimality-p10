# Exact theorem and interfaces

## Primary theorem (uncompiled specification)

Use `Point := ℝ × ℝ`; define squared Euclidean distance explicitly, not the default product metric (which need not be Euclidean). `Fin 10 → Point` permits repeated centers, which is equivalent to allowing up to ten disks and is at least as general as exactly ten distinct centers. The upper-bound construction has ten distinct centers.

```lean
namespace P10Optimality
abbrev Point := ℝ × ℝ
def sqDist (x c : Point) : ℝ := (x.1-c.1)^2 + (x.2-c.2)^2
def InSquare (x : Point) : Prop := 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1
def Covers (s : ℝ) (c : Fin 10 → Point) : Prop :=
  ∀ x : Point, InSquare x → ∃ i : Fin 10, sqDist x (c i) ≤ s^2
def FeasibleSquare (s : ℝ) : Prop := 0 ≤ s ∧ ∃ c : Fin 10 → Point, Covers s c
def rStar : ℝ := (4 * Real.sqrt 3 - 3) / 18
-- Required theorem statements (implement proofs, not axioms):
-- theorem upper_bound : FeasibleSquare rStar
-- theorem global_lower_bound (s : ℝ) (hs : FeasibleSquare s) : rStar ≤ s
-- theorem exact_p10_global_optimality : IsLeast {s : ℝ | FeasibleSquare s} rStar
end P10Optimality
```

The block above is a specification, not claimed compiled code. Use equivalent definitions if justified and prove equivalence to these statements. The least-feasible-radius statement establishes existence and optimality without constructing an abstract min/max operator. An optional corollary can identify the usual compact-domain p-center min-max objective, but this is not required. No theorem about finite-demand non-attainment is needed.

## Constants

`a = (3 - sqrt 3)/9`, `b = 1/6`, `r = rStar`, `rBar = 218240/1000000`. Prove `0 < a`, `0 < b`, `0 < r < rBar < 11/50`, `2*rBar < 1/2`, `r^2=a^2+b^2`, `r+2*a=1/2`, `a+r=1/2-a`. For exact arithmetic comparison use `sqrt 3 ≥ 0`, `(sqrt 3)^2=3`, and `((18*218240+3*1000000)^2 > 48*1000000^2)` over integers.

## Label convention (critical)

Groups 0..8 correspond to `A_ij=(i/2,j/2)` with **index 3*i+j** (i = x index, j = y index). Group 9 is extra disk E. In the horizontal layout bottom centers are groups 0,3,6; top 2,5,8; middle left-to-right 1,9,4,7. Transposition is `i ↔ j`, not just swapping x/y without relabeling. Reflecting a cover also relabels anchors. Every feasible cover with `s<r` has an injective selection of nine anchor centers; extend to a permutation of ten indices and treat the unused center as E. No uniqueness of assignment assumed.

## Required bridge theorems (suggested names)

- `project_cover`: clamp centers coordinatewise to Q, preserving coverage for nonnegative s.
- `label_anchors`: covering at `0 ≤ s ≤ rBar` implies a relabeled cover with nine specified anchor incidences.
- `anchor_grid_exclusion`: anchor disk cannot meet another parallel anchor grid line.
- `boundary_corner_exclusion`, `boundary_side_exclusion`: for a labeled cover at rBar (or smaller by monotonicity), E cannot lie in respectively `[0,rBar]^2`, `[0,rBar] × [rBar,1/2]`. Prove from concrete certificates, not hypotheses.
- `interior_and_quadrant_reduction`: E strictly inside `(rBar,1-rBar)^2`; independent reflections place it in `[rBar,1/2]^2` while preserving labeled cover.
- `profile_lower_bound`: if E is separated from boundary and centers are inside any of 18 exact product neighborhoods, `s ≥ r` for a cover. Equivalent contradiction for `s<r` sufficient.
- `complement_exclusion`: labeled cover at rBar with E in reduced quadrant cannot violate all 18 neighborhoods, using exact final witness.
- `global_lower_bound`: assume `s<r`, project, label, use boundary exclusions and reflect; either in a profile (analytic contradiction) or outside all profiles (finite exclusion contradiction at rBar).
- `exact_p10_global_optimality`: combine upper and lower bounds.

Each certificate theorem should be factored into a general soundness theorem for the finite checker, data validation, and the three particular closed computations. Never conflate `Covers` (all real points) with coverage of W (finite subset). Finite exclusion works only on the restricted center regions or complement of neighborhoods.
