/-!
# Stage D (part 1): labeled covers, anchor geometry, limit coverage, chords

Unit coordinates.  Centers are indexed by `ℕ` (only `i < 10` matter); index `3 i + j` (`i, j < 3`)
is the center assigned to the anchor `(i/2, j/2)`, index 9 is the extra center `E`.
-/

namespace P10Optimality

open Filter Topology

/-- anchor `i = 3 a + b` at `(a/2, b/2)` -/
noncomputable def anchor (i : ℕ) : Point := (((i / 3 : ℕ) : ℝ) / 2, ((i % 3 : ℕ) : ℝ) / 2)

/-- a labeled cover of the square at radius `s < 11/50`, centers in the square, `E` separated from
the boundary by more than `s` -/
structure LCover (s : ℝ) (d : ℕ → Point) : Prop where
  s_nonneg : 0 ≤ s
  s_small : s < 11 / 50
  cov : ∀ x, InSquare x → ∃ i < 10, sqDist x (d i) ≤ s ^ 2
  anc : ∀ i < 9, sqDist (anchor i) (d i) ≤ s ^ 2
  inQ : ∀ i < 10, InSquare (d i)
  E_sep : s < (d 9).1 ∧ (d 9).1 < 1 - s ∧ s < (d 9).2 ∧ (d 9).2 < 1 - s

/-- a point of the disk of an anchored center is within `2s` (per coordinate) of the anchor -/
theorem near_anchor (s : ℝ) (p c a : Point) (hp : sqDist p c ≤ s ^ 2) (ha : sqDist a c ≤ s ^ 2) :
    (p.1 - a.1) ^ 2 ≤ 4 * s ^ 2 ∧ (p.2 - a.2) ^ 2 ≤ 4 * s ^ 2 := by
  have := sqDist_le_four p a c s hp ha
  unfold sqDist at this
  constructor <;> nlinarith [sq_nonneg (p.1 - a.1), sq_nonneg (p.2 - a.2)]

theorem abs_le_of_sq_le' (x b : ℝ) (hb : 0 ≤ b) (h : x ^ 2 ≤ b ^ 2) : -b ≤ x ∧ x ≤ b := by
  constructor <;> nlinarith [sq_nonneg (x + b), sq_nonneg (x - b)]

/-- coordinates of a point in an anchored disk -/
theorem near_anchor' (s : ℝ) (hs : 0 ≤ s) (p c a : Point) (hp : sqDist p c ≤ s ^ 2)
    (ha : sqDist a c ≤ s ^ 2) :
    a.1 - 2 * s ≤ p.1 ∧ p.1 ≤ a.1 + 2 * s ∧ a.2 - 2 * s ≤ p.2 ∧ p.2 ≤ a.2 + 2 * s := by
  obtain ⟨h1, h2⟩ := near_anchor s p c a hp ha
  have e1 := abs_le_of_sq_le' (p.1 - a.1) (2 * s) (by linarith) (by nlinarith)
  have e2 := abs_le_of_sq_le' (p.2 - a.2) (2 * s) (by linarith) (by nlinarith)
  exact ⟨by linarith [e1.1], by linarith [e1.2], by linarith [e2.1], by linarith [e2.2]⟩

/-- **Limit coverage.**  If points `P + ε v` are eventually (as `ε ↓ 0`) covered by a disk of a
finite family, then `P` itself is covered by one of them (closedness). -/
theorem limit_cover (P v : Point) (r2 : ℝ) (C : List Point)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ c ∈ C, sqDist (mv P v ε) c ≤ r2) :
    ∃ c ∈ C, sqDist P c ≤ r2 := by
  by_contra hne
  push Not at hne
  have hev : ∀ c ∈ C, ∀ᶠ ε in 𝓝[>] (0 : ℝ), r2 < sqDist (mv P v ε) c := by
    intro c hc
    have hcont := (continuous_sqDist_mv P v c).continuousAt (x := 0)
    have h0 : r2 < sqDist (mv P v 0) c := by simpa [mv] using hne c hc
    exact (continuousAt_const.eventually_lt hcont h0).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, ⟨c, hc, hcov⟩, hfar⟩ := (h.and (eventually_forall_list C _ hev)).exists
  exact absurd hcov (not_le.mpr (hfar c hc))

/-! ## Cauchy–Schwarz for twelve terms -/

theorem cs12 (a : Fin 12 → ℝ) : (∑ i, a i) ^ 2 ≤ 12 * ∑ i, a i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this; linarith

/-! ## Transition points between two consecutive chords -/

/-- two closed disks whose traces cover a segment `[u, w]` of the line `y = 0`, the first containing
`(u, 0)` and the second `(w, 0)`, have a common point on that line -/
theorem trans_point (s u w : ℝ) (huw : u ≤ w) (ca cb : Point)
    (hu : sqDist (u, 0) ca ≤ s ^ 2) (hw : sqDist (w, 0) cb ≤ s ^ 2)
    (hcov : ∀ x, u ≤ x → x ≤ w → sqDist (x, 0) ca ≤ s ^ 2 ∨ sqDist (x, 0) cb ≤ s ^ 2) :
    ∃ B : ℝ, sqDist (B, 0) ca ≤ s ^ 2 ∧ sqDist (B, 0) cb ≤ s ^ 2 := by
  unfold sqDist at *
  simp only at hu hw hcov ⊢
  set ra := Real.sqrt (s ^ 2 - ca.2 ^ 2)
  set rb := Real.sqrt (s ^ 2 - cb.2 ^ 2)
  have hra2 : ra ^ 2 = s ^ 2 - ca.2 ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg (u - ca.1)])
  have hrb2 : rb ^ 2 = s ^ 2 - cb.2 ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg (w - cb.1)])
  have hra0 : 0 ≤ ra := Real.sqrt_nonneg _
  have hrb0 : 0 ≤ rb := Real.sqrt_nonneg _
  have memA : ∀ x, (x - ca.1) ^ 2 + (0 - ca.2) ^ 2 ≤ s ^ 2 ↔ ca.1 - ra ≤ x ∧ x ≤ ca.1 + ra := by
    intro x
    constructor
    · intro h
      have := abs_le_of_sq_le' (x - ca.1) ra hra0 (by nlinarith)
      constructor <;> linarith [this.1, this.2]
    · rintro ⟨h1, h2⟩
      have : (x - ca.1) ^ 2 ≤ ra ^ 2 := by nlinarith
      nlinarith
  have memB : ∀ x, (x - cb.1) ^ 2 + (0 - cb.2) ^ 2 ≤ s ^ 2 ↔ cb.1 - rb ≤ x ∧ x ≤ cb.1 + rb := by
    intro x
    constructor
    · intro h
      have := abs_le_of_sq_le' (x - cb.1) rb hrb0 (by nlinarith)
      constructor <;> linarith [this.1, this.2]
    · rintro ⟨h1, h2⟩
      have : (x - cb.1) ^ 2 ≤ rb ^ 2 := by nlinarith
      nlinarith
  rw [memA] at hu; rw [memB] at hw
  -- the chords overlap
  have hov : cb.1 - rb ≤ ca.1 + ra := by
    by_contra hc; push Not at hc
    set x := ((ca.1 + ra) + (cb.1 - rb)) / 2
    rcases hcov x (by simp only [x]; linarith) (by simp only [x]; linarith) with h | h
    · rw [memA] at h; simp only [x] at h; linarith [h.2]
    · rw [memB] at h; simp only [x] at h; linarith [h.1]
  refine ⟨max (ca.1 - ra) (cb.1 - rb), (memA _).mpr ⟨le_max_left _ _, max_le (by linarith) hov⟩,
    (memB _).mpr ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩⟩

/-! ## Top of a chord on a vertical line -/

theorem chord_top (s x0 : ℝ) (c : Point) (hc : (x0 - c.1) ^ 2 ≤ s ^ 2) :
    sqDist (x0, c.2 + Real.sqrt (s ^ 2 - (x0 - c.1) ^ 2)) c = s ^ 2 ∧
    ∀ ε > 0, s ^ 2 < sqDist (mv (x0, c.2 + Real.sqrt (s ^ 2 - (x0 - c.1) ^ 2)) (0, 1) ε) c := by
  have h2 : Real.sqrt (s ^ 2 - (x0 - c.1) ^ 2) ^ 2 = s ^ 2 - (x0 - c.1) ^ 2 := Real.sq_sqrt (by linarith)
  have h0 := Real.sqrt_nonneg (s ^ 2 - (x0 - c.1) ^ 2)
  constructor
  · unfold sqDist; simp only; nlinarith
  · intro ε hε
    unfold sqDist mv; simp only
    nlinarith

/-! ## Upper intersection of two circles -/

theorem circ_upper (s : ℝ) (c c' : Point) (hdx : 0 < c'.1 - c.1)
    (hl : (c'.1 - c.1) ^ 2 + (c'.2 - c.2) ^ 2 ≤ 4 * s ^ 2) :
    ∃ μ : ℝ, 0 ≤ μ ∧
      μ ^ 2 * ((c'.1 - c.1) ^ 2 + (c'.2 - c.2) ^ 2) = s ^ 2 - ((c'.1 - c.1) ^ 2 + (c'.2 - c.2) ^ 2) / 4 ∧
      let L : Point := ((c.1 + c'.1) / 2 - μ * (c'.2 - c.2), (c.2 + c'.2) / 2 + μ * (c'.1 - c.1))
      sqDist L c = s ^ 2 ∧ sqDist L c' = s ^ 2 ∧
      (∀ ε > 0, s ^ 2 < sqDist (mv L (-(c'.2 - c.2), c'.1 - c.1) ε) c) ∧
      (∀ ε > 0, s ^ 2 < sqDist (mv L (-(c'.2 - c.2), c'.1 - c.1) ε) c') := by
  set dx := c'.1 - c.1
  set dy := c'.2 - c.2
  set l2 := dx ^ 2 + dy ^ 2
  have hl2 : 0 < l2 := by positivity
  set μ := Real.sqrt (s ^ 2 / l2 - 1 / 4)
  have hμ0 : 0 ≤ μ := Real.sqrt_nonneg _
  have hge : 0 ≤ s ^ 2 / l2 - 1 / 4 := by
    rw [sub_nonneg, le_div_iff₀ hl2]; linarith
  have hμ2 : μ ^ 2 = s ^ 2 / l2 - 1 / 4 := Real.sq_sqrt hge
  have hμl : μ ^ 2 * l2 = s ^ 2 - l2 / 4 := by rw [hμ2]; field_simp
  refine ⟨μ, hμ0, hμl, ?_, ?_, ?_, ?_⟩
  · unfold sqDist; simp only
    have : ((c.1 + c'.1) / 2 - μ * dy - c.1) ^ 2 + ((c.2 + c'.2) / 2 + μ * dx - c.2) ^ 2
        = l2 / 4 + μ ^ 2 * l2 := by simp only [dx, dy, l2]; ring
    rw [this, hμl]; ring
  · unfold sqDist; simp only
    have : ((c.1 + c'.1) / 2 - μ * dy - c'.1) ^ 2 + ((c.2 + c'.2) / 2 + μ * dx - c'.2) ^ 2
        = l2 / 4 + μ ^ 2 * l2 := by simp only [dx, dy, l2]; ring
    rw [this, hμl]; ring
  · intro ε hε
    unfold sqDist mv; simp only
    have : ((c.1 + c'.1) / 2 - μ * dy + ε * -dy - c.1) ^ 2 + ((c.2 + c'.2) / 2 + μ * dx + ε * dx - c.2) ^ 2
        = l2 / 4 + (μ + ε) ^ 2 * l2 := by simp only [dx, dy, l2]; ring
    rw [this]; nlinarith [mul_pos hε hl2, mul_nonneg hμ0 hl2.le]
  · intro ε hε
    unfold sqDist mv; simp only
    have : ((c.1 + c'.1) / 2 - μ * dy + ε * -dy - c'.1) ^ 2 + ((c.2 + c'.2) / 2 + μ * dx + ε * dx - c'.2) ^ 2
        = l2 / 4 + (μ + ε) ^ 2 * l2 := by simp only [dx, dy, l2]; ring
    rw [this]; nlinarith [mul_pos hε hl2, mul_nonneg hμ0 hl2.le]

end P10Optimality
