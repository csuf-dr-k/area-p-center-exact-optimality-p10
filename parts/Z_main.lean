/-!
# Assembly: exact global optimality of `rStar` for ten disks covering the unit square

The boundary certificates `G1` (E in `[0,rBar]²`) and `G2` (E in `[0,rBar] × [rBar,1/2]`) and the
complement certificate `G3` (E in `[rBar,1/2]²`, all 18 layouts violated) are the kernel-checked
exclusion theorems above; `lower_of_certs` (Stage C) combines them with the analytic neighborhood
bound, and `upper_bound` (Stage B) gives feasibility of `rStar`.
-/

namespace P10Optimality

open P10Cert

/-- the two boundary certificates -/
noncomputable def bcerts : BCerts where
  I1 := G1
  n1 := 209
  c1 := 5
  t1 := G1tabs
  ok1 := G1ok
  box1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  x1 := G1excl
  I2 := G2
  n2 := 349
  c2 := 8
  t2 := G2tabs
  ok2 := G2ok
  box2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  x2 := G2excl

/-- **Global lower bound**: every feasible common radius is at least `rStar`. -/
theorem global_lower_bound (s : ℝ) (hs : FeasibleSquare s) : rStar ≤ s :=
  lower_of_certs bcerts G3 1333 29 G3tabs G3ok ⟨rfl, rfl, rfl, rfl, rfl⟩ G3excl s hs

/-- **Exact global optimality**: `rStar = (4√3 - 3)/18` is the least radius for which ten closed
disks cover the closed unit square. -/
theorem exact_p10_global_optimality : IsLeast {s : ℝ | FeasibleSquare s} rStar :=
  ⟨upper_bound, fun s hs => global_lower_bound s hs⟩

end P10Optimality
