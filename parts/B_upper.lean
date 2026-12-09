/-!
# Stage B: the explicit cover at radius `rStar` (affine-seam argument)

Centers: bottom row `(1/6,a),(1/2,a),(5/6,a)`, middle row `(0,1/2),(1/3,1/2),(2/3,1/2),(1,1/2)`,
top row = reflection of the bottom row about `y = 1/2`.  On each vertical line `x` between a
bottom-center abscissa `u` and an adjacent middle-center abscissa `v` (`|u - v| = 1/6`), the
bottom disk covers heights `[0, h]` and the middle disk covers `[h, 1/2]`, where `h` interpolates
affinely between `2a` (at `v`) and `a + r` (at `u`).  No square-root concavity is used.
-/

namespace P10Optimality

/-- Core seam inequality, parametrised by `t ∈ [0,1]` (position between `v` (t=0) and `u` (t=1)). -/
theorem seam_core (t y : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1/2) :
    ((1 - t) / 6)^2 + (y - aC)^2 ≤ rStar^2 ∨ (t / 6)^2 + (y - 1/2)^2 ≤ rStar^2 := by
  have ha := aC_pos
  have hr := rStar_pos
  have hsq := rStar_sq
  have hsum := rStar_add_two_aC
  have har := aC_le_rStar
  have hk : 0 ≤ 2 * t * (1 - t) * rStar * (rStar - aC) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0) (by linarith)) hr.le)
      (by linarith)
  by_cases hyh : y ≤ (1 - t) * (2 * aC) + t * (aC + rStar)
  · left
    by_cases hya : y ≤ aC
    · -- (y - a)² ≤ a², ((1-t)/6)² ≤ 1/36
      have h1 : (y - aC)^2 ≤ aC^2 := by nlinarith
      have h2 : ((1 - t) / 6)^2 ≤ (1/6)^2 := by
        have : 0 ≤ 1 - t := by linarith
        have : 1 - t ≤ 1 := by linarith
        nlinarith
      linarith
    · replace hya := (not_le.mp hya)
      -- 0 < y - a ≤ (1-t) a + t r
      have hup : y - aC ≤ (1 - t) * aC + t * rStar := by linarith
      have h1 : (y - aC)^2 ≤ ((1 - t) * aC + t * rStar)^2 := by
        have h0 : 0 ≤ y - aC := by linarith
        exact pow_le_pow_left₀ h0 hup 2
      have key : ((1 - t) / 6)^2 + ((1 - t) * aC + t * rStar)^2
          = rStar^2 - 2 * t * (1 - t) * rStar * (rStar - aC) := by
        have : (1/6 : ℝ)^2 = rStar^2 - aC^2 := by linarith
        linear_combination (1 - t)^2 * this
      nlinarith
  · right
    replace hyh := (not_le.mp hyh)
    have hup : 1/2 - y ≤ (1 - t) * rStar + t * aC := by linarith
    have h0 : 0 ≤ 1/2 - y := by linarith
    have h1 : (y - 1/2)^2 ≤ ((1 - t) * rStar + t * aC)^2 := by
      have := pow_le_pow_left₀ h0 hup 2
      nlinarith
    have key : (t / 6)^2 + ((1 - t) * rStar + t * aC)^2
        = rStar^2 - 2 * t * (1 - t) * rStar * (rStar - aC) := by
      have : (1/6 : ℝ)^2 = rStar^2 - aC^2 := by linarith
      linear_combination t^2 * this
    nlinarith

/-- Seam lemma in coordinates: `x` between `v` and `u` with `|u - v| = 1/6`, `0 ≤ y ≤ 1/2`. -/
theorem seam (u v x y : ℝ) (huv : (u - v)^2 = 1/36) (hx : (x - v) * (x - u) ≤ 0)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1/2) :
    (x - u)^2 + (y - aC)^2 ≤ rStar^2 ∨ (x - v)^2 + (y - 1/2)^2 ≤ rStar^2 := by
  have hne : u - v ≠ 0 := by
    intro h; rw [h] at huv; norm_num at huv
  set t := (x - v) / (u - v) with ht
  have hxv : x - v = t * (u - v) := by rw [ht]; field_simp
  have hxu : x - u = (t - 1) * (u - v) := by linear_combination hxv
  have htt : t * (t - 1) ≤ 0 := by
    have : (x - v) * (x - u) = t * (t - 1) * (u - v)^2 := by rw [hxv, hxu]; ring
    rw [this, huv] at hx
    linarith
  have ht0 : 0 ≤ t := by nlinarith
  have ht1 : t ≤ 1 := by nlinarith
  have e1 : (x - u)^2 = ((1 - t) / 6)^2 := by rw [hxu]; linear_combination (t - 1)^2 * huv
  have e2 : (x - v)^2 = (t / 6)^2 := by rw [hxv]; linear_combination t^2 * huv
  rw [e1, e2]
  exact seam_core t y ht0 ht1 hy0 hy1

/-- The ten centers of the optimal layout. -/
noncomputable def cStar : Fin 10 → Point :=
  ![(1/6, aC), (1/2, aC), (5/6, aC),
    (0, 1/2), (1/3, 1/2), (2/3, 1/2), (1, 1/2),
    (1/6, 1 - aC), (1/2, 1 - aC), (5/6, 1 - aC)]

/-- Lower half: bottom row index `jb`, matching middle index `jm`. -/
theorem lower_half (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1/2) :
    ∃ i : Fin 10, sqDist (x, y) (cStar i) ≤ rStar^2 := by
  have pick : ∀ (i k : Fin 10) (u v : ℝ), cStar i = (u, aC) → cStar k = (v, 1/2) →
      (u - v)^2 = 1/36 → (x - v) * (x - u) ≤ 0 →
      ∃ i : Fin 10, sqDist (x, y) (cStar i) ≤ rStar^2 := by
    intro i k u v hi hk huv hx
    rcases seam u v x y huv hx hy0 hy1 with h | h
    · exact ⟨i, by rw [hi]; simpa [sqDist] using h⟩
    · exact ⟨k, by rw [hk]; simpa [sqDist] using h⟩
  rcases le_total x (1/6) with h1 | h1
  · exact pick 0 3 (1/6) 0 rfl rfl (by norm_num) (by nlinarith)
  rcases le_total x (1/3) with h2 | h2
  · exact pick 0 4 (1/6) (1/3) rfl rfl (by norm_num) (by nlinarith)
  rcases le_total x (1/2) with h3 | h3
  · exact pick 1 4 (1/2) (1/3) rfl rfl (by norm_num) (by nlinarith)
  rcases le_total x (2/3) with h4 | h4
  · exact pick 1 5 (1/2) (2/3) rfl rfl (by norm_num) (by nlinarith)
  rcases le_total x (5/6) with h5 | h5
  · exact pick 2 5 (5/6) (2/3) rfl rfl (by norm_num) (by nlinarith)
  · exact pick 2 6 (5/6) 1 rfl rfl (by norm_num) (by nlinarith)

/-- Upper half by reflection `y ↦ 1 - y`. -/
theorem upper_half (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 1/2 ≤ y) (hy1 : y ≤ 1) :
    ∃ i : Fin 10, sqDist (x, y) (cStar i) ≤ rStar^2 := by
  have hy0' : 0 ≤ 1 - y := by linarith
  have hy1' : 1 - y ≤ 1/2 := by linarith
  have pick : ∀ (i k : Fin 10) (u v : ℝ), cStar i = (u, 1 - aC) → cStar k = (v, 1/2) →
      (u - v)^2 = 1/36 → (x - v) * (x - u) ≤ 0 →
      ∃ i : Fin 10, sqDist (x, y) (cStar i) ≤ rStar^2 := by
    intro i k u v hi hk huv hx
    rcases seam u v x (1 - y) huv hx hy0' hy1' with h | h
    · refine ⟨i, ?_⟩
      rw [hi]; simp only [sqDist]
      have : (y - (1 - aC))^2 = (1 - y - aC)^2 := by ring
      linarith
    · refine ⟨k, ?_⟩
      rw [hk]; simp only [sqDist]
      have : (y - 1/2)^2 = (1 - y - 1/2)^2 := by ring
      linarith
  rcases le_total x (1/6) with h1 | h1
  · exact pick 7 3 (1/6) 0 rfl rfl (by norm_num) (by nlinarith)
  rcases le_total x (1/3) with h2 | h2
  · exact pick 7 4 (1/6) (1/3) rfl rfl (by norm_num) (by nlinarith)
  rcases le_total x (1/2) with h3 | h3
  · exact pick 8 4 (1/2) (1/3) rfl rfl (by norm_num) (by nlinarith)
  rcases le_total x (2/3) with h4 | h4
  · exact pick 8 5 (1/2) (2/3) rfl rfl (by norm_num) (by nlinarith)
  rcases le_total x (5/6) with h5 | h5
  · exact pick 9 5 (5/6) (2/3) rfl rfl (by norm_num) (by nlinarith)
  · exact pick 9 6 (5/6) 1 rfl rfl (by norm_num) (by nlinarith)

theorem cStar_covers : Covers rStar cStar := by
  rintro ⟨x, y⟩ ⟨hx0, hx1, hy0, hy1⟩
  rcases le_total y (1/2) with h | h
  · exact lower_half x y hx0 hx1 hy0 h
  · exact upper_half x y hx0 hx1 h hy1

/-- **Upper bound.** Ten disks of radius `rStar` cover the closed unit square. -/
theorem upper_bound : FeasibleSquare rStar :=
  ⟨rStar_pos.le, cStar, cStar_covers⟩

end P10Optimality
