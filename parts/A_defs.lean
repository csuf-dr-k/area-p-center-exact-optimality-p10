/-!
# P10 exact global optimality — Stage A: definitions and exact constants

Definitions are verbatim from the handoff specification `THEOREM_SPEC.md`
(the only change is the compilation marker `noncomputable` on `rStar`, which
does not change the term).  Ten closed disks of common radius `s`, centers
unrestricted in the plane (repeats allowed), must cover the closed unit square.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P10Optimality

abbrev Point := ℝ × ℝ

/-- Squared Euclidean distance (explicit; not the sup metric of `ℝ × ℝ`). -/
def sqDist (x c : Point) : ℝ := (x.1 - c.1)^2 + (x.2 - c.2)^2

/-- Closed unit square. -/
def InSquare (x : Point) : Prop := 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1

/-- Ten closed disks of radius `s` (squared radius `s^2`) centered at `c i` cover the square. -/
def Covers (s : ℝ) (c : Fin 10 → Point) : Prop :=
  ∀ x : Point, InSquare x → ∃ i : Fin 10, sqDist x (c i) ≤ s^2

def FeasibleSquare (s : ℝ) : Prop := 0 ≤ s ∧ ∃ c : Fin 10 → Point, Covers s c

noncomputable def rStar : ℝ := (4 * Real.sqrt 3 - 3) / 18

/-! ## Exact constants -/

/-- `a = (3 - √3)/9`, the height of the bottom-row centers in the optimal layout. -/
noncomputable def aC : ℝ := (3 - Real.sqrt 3) / 9

/-- `rBar = 218240/10^6`, the certificate radius. -/
noncomputable def rBar : ℝ := 218240 / 1000000

theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem sqrt3_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3

theorem sqrt3_gt : (1.732 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt3_lt : Real.sqrt 3 < (1.7321 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem aC_pos : 0 < aC := by
  unfold aC; linarith [sqrt3_lt]

theorem rStar_pos : 0 < rStar := by
  unfold rStar; linarith [sqrt3_gt]

/-- `r² = a² + (1/6)²`. -/
theorem rStar_sq : rStar ^ 2 = aC ^ 2 + (1/6 : ℝ) ^ 2 := by
  unfold rStar aC
  linear_combination (1/27 : ℝ) * sqrt3_sq

/-- `r + 2a = 1/2`. -/
theorem rStar_add_two_aC : rStar + 2 * aC = 1/2 := by
  unfold rStar aC; ring

theorem aC_le_rStar : aC ≤ rStar := by
  unfold aC rStar; linarith [sqrt3_gt]

theorem rStar_lt_rBar : rStar < rBar := by
  unfold rStar rBar
  -- 4√3 - 3 < 18·0.21824  ⟸  √3 < (18·0.21824 + 3)/4 = 1.73208
  have h : Real.sqrt 3 < (1.73208 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem rBar_lt : rBar < 11/50 := by unfold rBar; norm_num

theorem two_rBar_lt_half : 2 * rBar < 1/2 := by unfold rBar; norm_num

theorem rBar_pos : 0 < rBar := by unfold rBar; norm_num

/-- Exact integer form used by the certificates: `(18R + 3D)^2 > 48 D^2` with
`R = 218240`, `D = 10^6`, equivalent to `rBar > rStar`. -/
theorem rBar_int_check : (48 : ℤ) * 1000000 ^ 2 < (18 * 218240 + 3 * 1000000) ^ 2 := by norm_num

/-! ## Elementary geometry -/

theorem sqDist_nonneg (x c : Point) : 0 ≤ sqDist x c := by
  unfold sqDist; positivity

theorem sqDist_comm (x c : Point) : sqDist x c = sqDist c x := by
  unfold sqDist; ring

/-- Convex combination identity for the squared distance. -/
theorem sqDist_comb (p q c : Point) (t : ℝ) :
    sqDist ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) c
      = (1 - t) * sqDist p c + t * sqDist q c - t * (1 - t) * sqDist p q := by
  unfold sqDist; ring

/-- Closed disks are convex. -/
theorem sqDist_convex (p q c : Point) (t ρ : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : sqDist p c ≤ ρ) (hq : sqDist q c ≤ ρ) :
    sqDist ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) c ≤ ρ := by
  rw [sqDist_comb]
  have h1 : 0 ≤ t * (1 - t) * sqDist p q :=
    mul_nonneg (mul_nonneg ht0 (by linarith)) (sqDist_nonneg p q)
  nlinarith

/-- Two points in a closed disk of radius `s ≥ 0` are within `2s`:
squared form `sqDist x y ≤ 4 s²`. -/
theorem sqDist_le_four (x y c : Point) (s : ℝ)
    (hx : sqDist x c ≤ s^2) (hy : sqDist y c ≤ s^2) : sqDist x y ≤ 4 * s^2 := by
  unfold sqDist at *
  -- |x - y|² ≤ 2|x-c|² + 2|y-c|² (parallelogram)
  nlinarith [sq_nonneg ((x.1 - c.1) + (y.1 - c.1)), sq_nonneg ((x.2 - c.2) + (y.2 - c.2))]

/-! ## Projection onto the square -/

/-- Clamp a coordinate to `[0,1]`. -/
noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

theorem clamp01_mem (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 := by
  unfold clamp01
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

theorem clamp01_sq_le (x t : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x - clamp01 t)^2 ≤ (x - t)^2 := by
  unfold clamp01
  rcases le_total t 1 with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total 0 t with h0 | h0
    · rw [max_eq_right h0]
    · rw [max_eq_left h0]; nlinarith
  · rw [min_eq_right h1, max_eq_right (by norm_num : (0:ℝ) ≤ 1)]; nlinarith

/-- Coordinatewise projection of a point onto the closed unit square. -/
noncomputable def proj (c : Point) : Point := (clamp01 c.1, clamp01 c.2)

theorem proj_inSquare (c : Point) : InSquare (proj c) := by
  unfold InSquare proj
  exact ⟨(clamp01_mem _).1, (clamp01_mem _).2, (clamp01_mem _).1, (clamp01_mem _).2⟩

theorem sqDist_proj_le (x c : Point) (hx : InSquare x) : sqDist x (proj c) ≤ sqDist x c := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  unfold sqDist proj
  exact add_le_add (clamp01_sq_le _ _ h1 h2) (clamp01_sq_le _ _ h3 h4)

/-- `project_cover`: projecting all centers onto the square preserves coverage. -/
theorem project_cover (s : ℝ) (c : Fin 10 → Point) (h : Covers s c) :
    Covers s (fun i => proj (c i)) := by
  intro x hx
  obtain ⟨i, hi⟩ := h x hx
  exact ⟨i, le_trans (sqDist_proj_le x (c i) hx) hi⟩

/-- Coverage is monotone in the (nonnegative) radius. -/
theorem covers_mono (s s' : ℝ) (c : Fin 10 → Point) (hs : 0 ≤ s) (hss : s ≤ s')
    (h : Covers s c) : Covers s' c := by
  intro x hx
  obtain ⟨i, hi⟩ := h x hx
  exact ⟨i, le_trans hi (by nlinarith)⟩

/-- Coverage is invariant under relabeling the centers by a surjection (in particular a permutation). -/
theorem covers_comp (s : ℝ) (c : Fin 10 → Point) (σ : Fin 10 → Fin 10)
    (hσ : Function.Surjective σ) (h : Covers s c) : Covers s (c ∘ σ) := by
  intro x hx
  obtain ⟨i, hi⟩ := h x hx
  obtain ⟨j, rfl⟩ := hσ i
  exact ⟨j, hi⟩

end P10Optimality
