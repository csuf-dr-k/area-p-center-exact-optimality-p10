/-!
# Stage F (soundness, part 2): exact geometry of the rounded candidates

Integer points in offset coordinates are viewed as real points via `pt`.  For each vertex type
of the vertex lemma, the corresponding integer candidate produced by `ccCands`, `vlCand`,
`hlCand` (or the exact corner / rightmost point) lies within 2 units per coordinate.
-/

namespace P10Cert

open P10Optimality

/-- integer point as a real point -/
def pt (p : ℕ × ℕ) : Point := ((p.1 : ℝ), (p.2 : ℝ))

theorem RR_real : ((RR : ℕ) : ℝ) = 218240 := by unfold RR; norm_num
theorem R2_eq : R2 = RR * RR := by unfold R2 RR; norm_num
theorem FR2_eq : FR2 = 4 * (RR * RR) := by unfold FR2 RR; norm_num
theorem K2_eq : K2 = KK * KK := by unfold K2 KK; norm_num
theorem TK_eq : TK = 2 * KK := by unfold TK KK; norm_num

theorem isIsq_spec (k n : ℕ) (h : isIsq k n = true) : k * k ≤ n ∧ n < (k + 1) * (k + 1) := by
  unfold isIsq sq at h
  simp only [Bool.and_eq_true, nble, nblt, nmul, decide_eq_true_eq] at h
  exact h

/-- floor-division estimate: `|(b - a)/T - q| < 2` when `|(b - a)/T - q|` is within 1 before flooring -/
theorem floorDiv_close (b a T : ℕ) (hT : 0 < T) (hab : a ≤ b) (q : ℝ)
    (hq : |((b : ℝ) - a) / T - q| < 1) : |(((b - a) / T : ℕ) : ℝ) - q| < 2 := by
  have h1 := Nat.div_mul_le_self (b - a) T
  have h2 := Nat.lt_div_mul_add (a := b - a) hT
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have c1 : (((b - a) / T : ℕ) : ℝ) * T ≤ (b : ℝ) - a := by
    have := (Nat.cast_le (α := ℝ)).mpr h1; push_cast [hab] at this; linarith
  have c2 : (b : ℝ) - a < (((b - a) / T : ℕ) : ℝ) * T + T := by
    have := (Nat.cast_lt (α := ℝ)).mpr h2; push_cast [hab] at this; linarith
  have e1 : (((b - a) / T : ℕ) : ℝ) ≤ ((b : ℝ) - a) / T := by rw [le_div_iff₀ hTr]; linarith
  have e2 : ((b : ℝ) - a) / T < (((b - a) / T : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hTr]; linarith
  rw [abs_lt] at hq ⊢
  constructor <;> linarith [hq.1, hq.2]

theorem floorDiv_close_add (b a T : ℕ) (hT : 0 < T) (q : ℝ)
    (hq : |((b : ℝ) + a) / T - q| < 1) : |(((b + a) / T : ℕ) : ℝ) - q| < 2 := by
  have := floorDiv_close (b + a) 0 T hT (Nat.zero_le _) q (by push_cast; simpa using hq)
  simpa using this

/-- Intersection points of two circles of radius `r` around distinct points. -/
theorem circle_param (x y u v : ℝ) (z : Point) (r : ℝ)
    (hne : (u - x) ^ 2 + (v - y) ^ 2 ≠ 0)
    (h1 : sqDist z (x, y) = r ^ 2) (h2 : sqDist z (u, v) = r ^ 2) :
    ∃ μ : ℝ, z.1 = (x + u) / 2 - μ * (v - y) ∧ z.2 = (y + v) / 2 + μ * (u - x) ∧
      4 * μ ^ 2 * ((u - x) ^ 2 + (v - y) ^ 2) = 4 * r ^ 2 - ((u - x) ^ 2 + (v - y) ^ 2) := by
  unfold sqDist at h1 h2
  simp only at h1 h2
  have horth : (z.1 - (x + u) / 2) * (u - x) + (z.2 - (y + v) / 2) * (v - y) = 0 := by
    linear_combination (h1 - h2) / 2
  obtain ⟨L, hL⟩ : ∃ L, L = (u - x) ^ 2 + (v - y) ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (z.2 - (y + v) / 2) * (u - x) - (z.1 - (x + u) / 2) * (v - y) := ⟨_, rfl⟩
  rw [← hL] at hne ⊢
  have k1 : (z.1 - (x + u) / 2) * L = -(P * (v - y)) := by
    rw [hL, hP]; linear_combination (u - x) * horth
  have k2 : (z.2 - (y + v) / 2) * L = P * (u - x) := by
    rw [hL, hP]; linear_combination (v - y) * horth
  have k3 : 4 * P ^ 2 = (4 * r ^ 2 - L) * L := by
    rw [hL, hP]
    linear_combination (4 * ((u - x) ^ 2 + (v - y) ^ 2)) * h1 +
      (-4 * ((z.1 - (x + u) / 2) * (u - x) + (z.2 - (y + v) / 2) * (v - y) +
        ((u - x) ^ 2 + (v - y) ^ 2))) * horth
  refine ⟨P / L, ?_, ?_, ?_⟩
  · have : P / L * (v - y) = -(z.1 - (x + u) / 2) := by
      rw [div_mul_eq_mul_div, div_eq_iff hne]; linarith [k1]
    linarith
  · have : P / L * (u - x) = z.2 - (y + v) / 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff hne]; linarith [k2]
    linarith
  · have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hne
    rw [div_pow, mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, div_eq_iff hL2]
    rw [pow_two L, ← mul_assoc, k3]; ring

theorem adiff_real (a b : ℕ) : ((adiff a b : ℕ) : ℝ) = |(a : ℝ) - b| := by
  have h := congrArg (Int.cast : ℤ → ℝ) (adiff_int a b)
  push_cast at h; exact h

theorem d2_real (x y u v : ℕ) : ((d2 x y u v : ℕ) : ℝ) = ((x : ℝ) - u) ^ 2 + ((y : ℝ) - v) ^ 2 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (d2_int x y u v)
  push_cast at h; exact h

theorem sqDist_pt (p q : ℕ × ℕ) : sqDist (pt p) (pt q) = ((d2 p.1 p.2 q.1 q.2 : ℕ) : ℝ) := by
  rw [d2_real]; rfl

theorem ccCands_eq (s t : ℕ × ℕ) :
    ccCands s t = ccCandsK s t (d2 s.1 s.2 t.1 t.2) (isq (ccN (d2 s.1 s.2 t.1 t.2))) := by
  unfold ccCands; rw [fz_eq, fz_eq]

theorem ccCandsK_spec (s t : ℕ × ℕ) (L k : ℕ) (hnos : ∀ p ∈ ccCandsK s t L k, p.1 ≠ 0)
    (hL1 : L ≤ FR2) (hL2 : 0 < L) : isIsq k (ccN L) = true ∧ ccCandsK s t L k = ccPair s t k := by
  unfold ccCandsK at hnos ⊢
  have h : (Nat.ble L FR2 && Nat.blt 0 L) = true := by
    rw [Bool.and_eq_true, nble, nblt, decide_eq_true_iff, decide_eq_true_iff]; exact ⟨hL1, hL2⟩
  rw [h, Bool.cond_true] at hnos ⊢
  generalize ccN L = N at hnos ⊢
  by_cases hv : isIsq k N = true
  · rw [hv, Bool.cond_true]; exact ⟨rfl, rfl⟩
  · rw [Bool.not_eq_true] at hv
    rw [hv] at hnos
    exact absurd rfl (hnos (0, 0) (List.mem_singleton_self _))

theorem ccPair_eq (s t : ℕ × ℕ) (k : ℕ) :
    ccPair s t k =
      if (decide (s.1 ≤ t.1) ^^ decide (s.2 ≤ t.2)) = true then
        [(((s.1 + t.1) * KK - adiff t.2 s.2 * k) / TK, ((s.2 + t.2) * KK - adiff t.1 s.1 * k) / TK),
         (((s.1 + t.1) * KK + adiff t.2 s.2 * k) / TK, ((s.2 + t.2) * KK + adiff t.1 s.1 * k) / TK)]
      else
        [(((s.1 + t.1) * KK - adiff t.2 s.2 * k) / TK, ((s.2 + t.2) * KK + adiff t.1 s.1 * k) / TK),
         (((s.1 + t.1) * KK + adiff t.2 s.2 * k) / TK, ((s.2 + t.2) * KK - adiff t.1 s.1 * k) / TK)] := by
  unfold ccPair
  simp only [nadd, nsub, nmul, ndiv, nble]
  split_ifs with h <;> simp [h, cond]

/-- one coordinate estimate with a generic scale `T = 2K` -/
theorem coord_close (b δ k T : ℕ) (hT : 0 < T) (μa m : ℝ) (hb : (b : ℝ) = T * m)
    (hk1 : (k : ℝ) ≤ T * μa) (hk2 : T * μa < k + 1)
    (hδ : (δ : ℝ) < T) (hab : δ * k ≤ b) :
    |((((b - δ * k) / T : ℕ)) : ℝ) - (m - δ * μa)| < 2 ∧
    |((((b + δ * k) / T : ℕ)) : ℝ) - (m + δ * μa)| < 2 := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hδ0 : (0 : ℝ) ≤ δ := by positivity
  -- e := δ μa - δ k / T ∈ [0, 1)
  have e1 : (0 : ℝ) ≤ δ * μa - δ * k / T := by
    have : (δ : ℝ) * k ≤ δ * (T * μa) := mul_le_mul_of_nonneg_left hk1 hδ0
    have h2 : (δ : ℝ) * k / T ≤ δ * μa := by rw [div_le_iff₀ hTr]; linarith
    linarith
  have e2 : δ * μa - δ * k / T < (1 : ℝ) := by
    have h0 : (δ : ℝ) * (T * μa) ≤ δ * (k + 1) := mul_le_mul_of_nonneg_left hk2.le hδ0
    have h3 : (δ : ℝ) * μa - δ * k / T ≤ δ / T := by
      have : (δ : ℝ) * μa ≤ (δ * k + δ) / T := by rw [le_div_iff₀ hTr]; nlinarith
      have : ((δ : ℝ) * k + δ) / T = δ * k / T + δ / T := by ring
      linarith
    have h4 : (δ : ℝ) / T < 1 := by rw [div_lt_one hTr]; exact hδ
    linarith
  have key1 : ((b : ℝ) - δ * k) / T - (m - δ * μa) = δ * μa - δ * k / T := by
    rw [hb]; field_simp; ring
  have key2 : ((b : ℝ) + δ * k) / T - (m + δ * μa) = -(δ * μa - δ * k / T) := by
    rw [hb]; field_simp; ring
  constructor
  · apply floorDiv_close b (δ * k) T hT hab
    push_cast; rw [key1, abs_lt]; constructor <;> linarith
  · apply floorDiv_close_add b (δ * k) T hT
    push_cast; rw [key2, abs_neg, abs_lt]; constructor <;> linarith

/-- `k ≤ 2K|μ| < k+1` from the verified integer square root of `⌊(4R²-L)K²/L⌋` and `4μ²L = 4R²-L`. -/
theorem root_bounds (L k : ℕ) (hLpos : 0 < L) (hLF : L ≤ FR2) (hver : isIsq k (ccN L) = true)
    (μ : ℝ) (hμ : 4 * μ ^ 2 * L = 4 * ((RR : ℕ) : ℝ) ^ 2 - L) :
    (k : ℝ) ≤ (TK : ℕ) * |μ| ∧ ((TK : ℕ) : ℝ) * |μ| < k + 1 := by
  obtain ⟨hk1, hk2⟩ := isIsq_spec k _ hver
  have hLr0 : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hNe : ccN L = (FR2 - L) * K2 / L := by unfold ccN; simp only [ndiv, nmul, nsub]
  rw [hNe] at hk1 hk2
  set N := (FR2 - L) * K2 / L with hN
  have hTr : (((FR2 - L : ℕ)) : ℝ) = 4 * ((RR : ℕ) : ℝ) ^ 2 - L := by
    rw [Nat.cast_sub hLF, FR2_eq]; push_cast; ring
  have hN1 : (N : ℝ) * L ≤ (((FR2 - L : ℕ)) : ℝ) * ((K2 : ℕ) : ℝ) := by
    have := Nat.div_mul_le_self ((FR2 - L) * K2) L; rw [← hN] at this; exact_mod_cast this
  have hN2 : (((FR2 - L : ℕ)) : ℝ) * ((K2 : ℕ) : ℝ) < ((N : ℝ) + 1) * L := by
    have := Nat.lt_div_mul_add (a := (FR2 - L) * K2) hLpos
    rw [← hN] at this
    have h' : (FR2 - L) * K2 < (N + 1) * L := by rw [add_mul, one_mul]; exact this
    exact_mod_cast h'
  have hK2r : ((K2 : ℕ) : ℝ) * 4 = ((TK : ℕ) : ℝ) ^ 2 := by rw [K2_eq, TK_eq]; push_cast; ring
  have hk1r : (k : ℝ) * k ≤ N := by exact_mod_cast hk1
  have hk2r : (N : ℝ) + 1 ≤ (k + 1) * (k + 1) := by exact_mod_cast hk2
  have hw2 : (((TK : ℕ) : ℝ) * |μ|) ^ 2 * L = (((FR2 - L : ℕ)) : ℝ) * ((K2 : ℕ) : ℝ) := by
    rw [hTr, mul_pow, sq_abs, ← hK2r]; nlinarith [hμ]
  have hw0 : (0 : ℝ) ≤ ((TK : ℕ) : ℝ) * |μ| := by positivity
  constructor
  · by_contra h; push Not at h
    have h' : (((TK : ℕ) : ℝ) * |μ|) ^ 2 < (k : ℝ) * k := by nlinarith
    have : (((TK : ℕ) : ℝ) * |μ|) ^ 2 * L < (k : ℝ) * k * L := mul_lt_mul_of_pos_right h' hLr0
    nlinarith
  · by_contra h; push Not at h
    have h' : ((k : ℝ) + 1) * (k + 1) ≤ (((TK : ℕ) : ℝ) * |μ|) ^ 2 := by nlinarith
    have : ((k : ℝ) + 1) * (k + 1) * L ≤ (((TK : ℕ) : ℝ) * |μ|) ^ 2 * L :=
      mul_le_mul_of_nonneg_right h' hLr0.le
    nlinarith

/-- no truncation in `(s.1 + t.1) K - |δ| k` -/
theorem no_trunc (a b δ k : ℕ) (μ : ℝ) (ha : OFF ≤ a) (hb : OFF ≤ b)
    (hk : (k : ℝ) ≤ (TK : ℕ) * |μ|) (hδμ : (δ : ℝ) * |μ| ≤ 218240) : δ * k ≤ (a + b) * KK := by
  have hTK : ((TK : ℕ) : ℝ) = 2 * ((KK : ℕ) : ℝ) := by rw [TK_eq]; push_cast; ring
  have hKK : (0 : ℝ) ≤ ((KK : ℕ) : ℝ) := by positivity
  have hOFF : ((OFF : ℕ) : ℝ) = 524288 := by unfold OFF; norm_num
  have h1 : (δ : ℝ) * k ≤ δ * ((TK : ℕ) * |μ|) := mul_le_mul_of_nonneg_left hk (by positivity)
  have h3 : ((a : ℝ) + b) ≥ 2 * 524288 := by
    have : ((OFF : ℕ) : ℝ) ≤ a := by exact_mod_cast ha
    have : ((OFF : ℕ) : ℝ) ≤ b := by exact_mod_cast hb
    rw [hOFF] at *; linarith
  have : ((δ * k : ℕ) : ℝ) ≤ (((a + b) * KK : ℕ) : ℝ) := by
    push_cast
    rw [hTK] at h1
    nlinarith
  exact_mod_cast this

set_option maxHeartbeats 4000000 in
/-- **Circle-circle rounding.**  For a verified integer square root `k` of the radicand, every
intersection point of the circles of radius `RR` around two distinct witnesses has one of the two
rounded candidates `ccPair s t k` within 2 units per coordinate. -/
theorem cc_close (s t : ℕ × ℕ) (hs : OFF ≤ s.1 ∧ OFF ≤ s.2) (ht : OFF ≤ t.1 ∧ OFF ≤ t.2)
    (hne : s ≠ t) (z : Point) (hzs : sqDist z (pt s) = ((RR : ℕ) : ℝ) ^ 2)
    (hzt : sqDist z (pt t) = ((RR : ℕ) : ℝ) ^ 2) (k : ℕ)
    (hver0 : isIsq k (ccN (d2 s.1 s.2 t.1 t.2)) = true) :
    ∃ c ∈ ccPair s t k, |(c.1 : ℝ) - z.1| < 2 ∧ |(c.2 : ℝ) - z.2| < 2 := by
  obtain ⟨L, hLdef⟩ : ∃ L, d2 s.1 s.2 t.1 t.2 = L := ⟨_, rfl⟩
  rw [hLdef] at hver0
  have hLr : (L : ℝ) = ((t.1 : ℝ) - s.1) ^ 2 + ((t.2 : ℝ) - s.2) ^ 2 := by
    rw [← hLdef, d2_real]; ring
  have hR : ((RR : ℕ) : ℝ) = 218240 := RR_real
  have hLpos : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · exfalso; apply hne
      have : ((t.1 : ℝ) - s.1) ^ 2 + ((t.2 : ℝ) - s.2) ^ 2 = 0 := by rw [← hLr, h0]; simp
      have h1 : (t.1 : ℝ) = s.1 := by nlinarith [sq_nonneg ((t.1 : ℝ) - s.1), sq_nonneg ((t.2 : ℝ) - s.2)]
      have h2 : (t.2 : ℝ) = s.2 := by nlinarith [sq_nonneg ((t.1 : ℝ) - s.1), sq_nonneg ((t.2 : ℝ) - s.2)]
      exact Prod.ext (by exact_mod_cast h1.symm) (by exact_mod_cast h2.symm)
    · exact h0
  have hL4 : (L : ℝ) ≤ 4 * ((RR : ℕ) : ℝ) ^ 2 := by
    have := sqDist_le_four (pt s) (pt t) z ((RR : ℕ) : ℝ) (by rw [sqDist_comm]; exact hzs.le)
      (by rw [sqDist_comm]; exact hzt.le)
    rw [sqDist_pt, hLdef] at this; exact this
  have hLF : L ≤ FR2 := by
    have : (L : ℝ) ≤ (FR2 : ℕ) := by rw [FR2_eq]; push_cast; nlinarith [hL4]
    exact_mod_cast this
  have hver := hver0
  rw [ccPair_eq]
  obtain ⟨μ, hz1, hz2, hμ⟩ := circle_param (s.1 : ℝ) (s.2 : ℝ) (t.1 : ℝ) (t.2 : ℝ) z ((RR : ℕ) : ℝ)
    (by rw [← hLr]; exact_mod_cast hLpos.ne') hzs hzt
  rw [← hLr] at hμ
  obtain ⟨hkw, hwk⟩ := root_bounds L k hLpos hLF hver μ hμ
  rw [hR] at hL4 hμ
  have hTKv : ((TK : ℕ) : ℝ) = 2000000000 := by unfold TK; norm_num
  -- |δ| |μ| ≤ R for δ = dx, dy
  have hμd : ∀ δ : ℝ, δ ^ 2 ≤ L → |δ| * |μ| ≤ 218240 := by
    intro δ hδ
    have : (2 * (|δ| * |μ|)) ^ 2 ≤ (2 * 218240) ^ 2 := by
      have e : (2 * (|δ| * |μ|)) ^ 2 = 4 * μ ^ 2 * δ ^ 2 := by rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
      rw [e]; nlinarith [sq_nonneg μ]
    nlinarith [abs_nonneg δ, abs_nonneg μ]
  have hdx := hμd ((t.1 : ℝ) - s.1) (by rw [hLr]; nlinarith [sq_nonneg ((t.2 : ℝ) - s.2)])
  have hdy := hμd ((t.2 : ℝ) - s.2) (by rw [hLr]; nlinarith [sq_nonneg ((t.1 : ℝ) - s.1)])
  have hax : ((adiff t.1 s.1 : ℕ) : ℝ) < (TK : ℕ) := by
    rw [adiff_real, hTKv]
    have : ((t.1 : ℝ) - s.1) ^ 2 ≤ 4 * 218240 ^ 2 := by nlinarith [sq_nonneg ((t.2 : ℝ) - s.2)]
    exact lt_of_le_of_lt (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (by norm_num : (436480 : ℝ) < 2000000000)
  have hay : ((adiff t.2 s.2 : ℕ) : ℝ) < (TK : ℕ) := by
    rw [adiff_real, hTKv]
    have : ((t.2 : ℝ) - s.2) ^ 2 ≤ 4 * 218240 ^ 2 := by nlinarith [sq_nonneg ((t.1 : ℝ) - s.1)]
    exact lt_of_le_of_lt (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (by norm_num : (436480 : ℝ) < 2000000000)
  have hab_y := no_trunc s.1 t.1 (adiff t.2 s.2) k μ hs.1 ht.1 hkw (by rw [adiff_real]; exact hdy)
  have hab_x := no_trunc s.2 t.2 (adiff t.1 s.1) k μ hs.2 ht.2 hkw (by rw [adiff_real]; exact hdx)
  have hTKp : 0 < TK := by unfold TK; norm_num
  have hbx : (((s.1 + t.1) * KK : ℕ) : ℝ) = (TK : ℕ) * (((s.1 : ℝ) + t.1) / 2) := by
    rw [TK_eq]; push_cast; ring
  have hby : (((s.2 + t.2) * KK : ℕ) : ℝ) = (TK : ℕ) * (((s.2 : ℝ) + t.2) / 2) := by
    rw [TK_eq]; push_cast; ring
  obtain ⟨hA, hB⟩ := coord_close ((s.1 + t.1) * KK) (adiff t.2 s.2) k TK hTKp |μ| _ hbx
    hkw hwk hay hab_y
  obtain ⟨hC, hE⟩ := coord_close ((s.2 + t.2) * KK) (adiff t.1 s.1) k TK hTKp |μ| _ hby
    hkw hwk hax hab_x
  simp only [adiff_real] at hA hB hC hE
  have absm : ∀ a : ℝ, |a| * |μ| = |μ * a| := fun a => by rw [abs_mul, mul_comm]
  have zA : 0 ≤ μ * ((t.2 : ℝ) - s.2) → z.1 = ((s.1 : ℝ) + t.1) / 2 - |(t.2 : ℝ) - s.2| * |μ| := by
    intro h; rw [absm, abs_of_nonneg h]; exact hz1
  have zB : μ * ((t.2 : ℝ) - s.2) ≤ 0 → z.1 = ((s.1 : ℝ) + t.1) / 2 + |(t.2 : ℝ) - s.2| * |μ| := by
    intro h; rw [absm, abs_of_nonpos h, hz1]; ring
  have zE : 0 ≤ μ * ((t.1 : ℝ) - s.1) → z.2 = ((s.2 : ℝ) + t.2) / 2 + |(t.1 : ℝ) - s.1| * |μ| := by
    intro h; rw [absm, abs_of_nonneg h]; exact hz2
  have zC : μ * ((t.1 : ℝ) - s.1) ≤ 0 → z.2 = ((s.2 : ℝ) + t.2) / 2 - |(t.1 : ℝ) - s.1| * |μ| := by
    intro h; rw [absm, abs_of_nonpos h, hz2]; ring
  -- sign case analysis
  set A := ((s.1 + t.1) * KK - adiff t.2 s.2 * k) / TK
  set B := ((s.1 + t.1) * KK + adiff t.2 s.2 * k) / TK
  set C := ((s.2 + t.2) * KK - adiff t.1 s.1 * k) / TK
  set E := ((s.2 + t.2) * KK + adiff t.1 s.1 * k) / TK
  have m1 : ∀ p q : ℕ × ℕ, p ∈ [p, q] := fun p q => List.mem_cons_self
  have m2 : ∀ p q : ℕ × ℕ, q ∈ [p, q] := fun p q => List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have cxr : s.1 ≤ t.1 ↔ (s.1 : ℝ) ≤ t.1 := Nat.cast_le.symm
  have cyr : s.2 ≤ t.2 ↔ (s.2 : ℝ) ≤ t.2 := Nat.cast_le.symm
  by_cases cx : s.1 ≤ t.1 <;> by_cases cy : s.2 ≤ t.2
  · -- dx ≥ 0, dy ≥ 0 : list [(A,E),(B,C)]
    have hx : (0 : ℝ) ≤ (t.1 : ℝ) - s.1 := by linarith [cxr.mp cx]
    have hy : (0 : ℝ) ≤ (t.2 : ℝ) - s.2 := by linarith [cyr.mp cy]
    simp only [cx, cy, decide_true, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
    rcases le_total 0 μ with hμ0 | hμ0
    · exact ⟨(A, E), m1 _ _, by rw [zA (mul_nonneg hμ0 hy)]; exact hA, by rw [zE (mul_nonneg hμ0 hx)]; exact hE⟩
    · exact ⟨(B, C), m2 _ _, by rw [zB (mul_nonpos_of_nonpos_of_nonneg hμ0 hy)]; exact hB,
        by rw [zC (mul_nonpos_of_nonpos_of_nonneg hμ0 hx)]; exact hC⟩
  · -- dx ≥ 0, dy < 0 : list [(A,C),(B,E)]
    have hx : (0 : ℝ) ≤ (t.1 : ℝ) - s.1 := by linarith [cxr.mp cx]
    have hy : (t.2 : ℝ) - s.2 ≤ 0 := by have := mt cyr.mpr cy; push Not at this; linarith
    simp only [cx, cy, decide_true, decide_false, Bool.xor_false, ↓reduceIte]
    rcases le_total 0 μ with hμ0 | hμ0
    · exact ⟨(B, E), m2 _ _, by rw [zB (mul_nonpos_of_nonneg_of_nonpos hμ0 hy)]; exact hB,
        by rw [zE (mul_nonneg hμ0 hx)]; exact hE⟩
    · exact ⟨(A, C), m1 _ _, by rw [zA (mul_nonneg_of_nonpos_of_nonpos hμ0 hy)]; exact hA,
        by rw [zC (mul_nonpos_of_nonpos_of_nonneg hμ0 hx)]; exact hC⟩
  · -- dx < 0, dy ≥ 0 : list [(A,C),(B,E)]
    have hx : (t.1 : ℝ) - s.1 ≤ 0 := by have := mt cxr.mpr cx; push Not at this; linarith
    have hy : (0 : ℝ) ≤ (t.2 : ℝ) - s.2 := by linarith [cyr.mp cy]
    simp only [cx, cy, decide_true, decide_false, Bool.false_xor, ↓reduceIte]
    rcases le_total 0 μ with hμ0 | hμ0
    · exact ⟨(A, C), m1 _ _, by rw [zA (mul_nonneg hμ0 hy)]; exact hA,
        by rw [zC (mul_nonpos_of_nonneg_of_nonpos hμ0 hx)]; exact hC⟩
    · exact ⟨(B, E), m2 _ _, by rw [zB (mul_nonpos_of_nonpos_of_nonneg hμ0 hy)]; exact hB,
        by rw [zE (mul_nonneg_of_nonpos_of_nonpos hμ0 hx)]; exact hE⟩
  · -- dx < 0, dy < 0 : list [(A,E),(B,C)]
    have hx : (t.1 : ℝ) - s.1 ≤ 0 := by have := mt cxr.mpr cx; push Not at this; linarith
    have hy : (t.2 : ℝ) - s.2 ≤ 0 := by have := mt cyr.mpr cy; push Not at this; linarith
    simp only [cx, cy, decide_false, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
    rcases le_total 0 μ with hμ0 | hμ0
    · exact ⟨(B, C), m2 _ _, by rw [zB (mul_nonpos_of_nonneg_of_nonpos hμ0 hy)]; exact hB,
        by rw [zC (mul_nonpos_of_nonneg_of_nonpos hμ0 hx)]; exact hC⟩
    · exact ⟨(A, E), m1 _ _, by rw [zA (mul_nonneg_of_nonpos_of_nonpos hμ0 hy)]; exact hA,
        by rw [zE (mul_nonneg_of_nonpos_of_nonpos hμ0 hx)]; exact hE⟩

/-- root of a verified integer square root -/
theorem isq_root (t m : ℕ) (hv : isIsq t m = true) (y : ℝ) (hy0 : 0 ≤ y) (hy : y ^ 2 = m) :
    (t : ℝ) ≤ y ∧ y < t + 1 := by
  obtain ⟨h1, h2⟩ := isIsq_spec t m hv
  have h1r : (t : ℝ) * t ≤ m := by exact_mod_cast h1
  have h2r : (m : ℝ) < (t + 1) * (t + 1) := by exact_mod_cast h2
  constructor
  · by_contra h; push Not at h; nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  · by_contra h; push Not at h; nlinarith

theorem vlCand_eq (a : ℕ) (w : ℕ × ℕ) :
    vlCand a w = vlCandK a w (sq (adiff a w.1)) (isq (Nat.sub R2 (sq (adiff a w.1)))) := by
  unfold vlCand; rw [fz_eq, fz_eq]

theorem hlCand_eq (b : ℕ) (w : ℕ × ℕ) :
    hlCand b w = hlCandK b w (sq (adiff b w.2)) (isq (Nat.sub R2 (sq (adiff b w.2)))) := by
  unfold hlCand; rw [fz_eq, fz_eq]

theorem sq_adiff_real (a b : ℕ) : ((sq (adiff a b) : ℕ) : ℝ) = ((a : ℝ) - b) ^ 2 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (adiff_sq_int a b)
  push_cast at h; exact h

theorem R2_real : ((R2 : ℕ) : ℝ) = ((RR : ℕ) : ℝ) ^ 2 := by rw [R2_eq]; push_cast; ring

/-- **Vertical-line rounding.**  For a verified root `t` of `R² - (a - w.1)²`, the candidate
`(a, w.2 + t)` is within 2 of the upper intersection point. -/
theorem vl_close (a : ℕ) (w : ℕ × ℕ) (z : Point) (hza : z.1 = a)
    (hzw : sqDist z (pt w) = ((RR : ℕ) : ℝ) ^ 2) (hup : (w.2 : ℝ) ≤ z.2) (t : ℕ)
    (hv : isIsq t (Nat.sub R2 (sq (adiff a w.1))) = true) :
    sq (adiff a w.1) ≤ R2 ∧ |((w.2 + t : ℕ) : ℝ) - z.2| < 2 := by
  have her : ((sq (adiff a w.1) : ℕ) : ℝ) = ((a : ℝ) - w.1) ^ 2 := sq_adiff_real a w.1
  unfold sqDist pt at hzw; simp only at hzw
  rw [hza] at hzw
  have hsq : (z.2 - w.2) ^ 2 = ((R2 : ℕ) : ℝ) - (sq (adiff a w.1) : ℕ) := by rw [R2_real, her]; linarith
  have he1 : sq (adiff a w.1) ≤ R2 := by
    have : ((sq (adiff a w.1) : ℕ) : ℝ) ≤ (R2 : ℕ) := by nlinarith [sq_nonneg (z.2 - w.2)]
    exact_mod_cast this
  have hm : ((Nat.sub R2 (sq (adiff a w.1)) : ℕ) : ℝ) = ((R2 : ℕ) : ℝ) - (sq (adiff a w.1) : ℕ) := by
    rw [nsub, Nat.cast_sub he1]
  obtain ⟨h1, h2⟩ := isq_root t _ hv (z.2 - w.2) (by linarith) (by rw [hsq, hm])
  refine ⟨he1, ?_⟩
  push_cast
  rw [abs_lt]; constructor <;> linarith

/-- **Horizontal-line rounding.** -/
theorem hl_close (b : ℕ) (w : ℕ × ℕ) (z : Point) (hzb : z.2 = b)
    (hzw : sqDist z (pt w) = ((RR : ℕ) : ℝ) ^ 2) (hright : (w.1 : ℝ) ≤ z.1) (t : ℕ)
    (hv : isIsq t (Nat.sub R2 (sq (adiff b w.2))) = true) :
    sq (adiff b w.2) ≤ R2 ∧ |((w.1 + t : ℕ) : ℝ) - z.1| < 2 := by
  have her : ((sq (adiff b w.2) : ℕ) : ℝ) = ((b : ℝ) - w.2) ^ 2 := sq_adiff_real b w.2
  unfold sqDist pt at hzw; simp only at hzw
  rw [hzb] at hzw
  have hsq : (z.1 - w.1) ^ 2 = ((R2 : ℕ) : ℝ) - (sq (adiff b w.2) : ℕ) := by rw [R2_real, her]; linarith
  have he1 : sq (adiff b w.2) ≤ R2 := by
    have : ((sq (adiff b w.2) : ℕ) : ℝ) ≤ (R2 : ℕ) := by nlinarith [sq_nonneg (z.1 - w.1)]
    exact_mod_cast this
  have hm : ((Nat.sub R2 (sq (adiff b w.2)) : ℕ) : ℝ) = ((R2 : ℕ) : ℝ) - (sq (adiff b w.2) : ℕ) := by
    rw [nsub, Nat.cast_sub he1]
  obtain ⟨h1, h2⟩ := isq_root t _ hv (z.1 - w.1) (by linarith) (by rw [hsq, hm])
  refine ⟨he1, ?_⟩
  push_cast
  rw [abs_lt]; constructor <;> linarith

/-- **Slack.**  A point within 2 per coordinate of a point covered at radius `R` is within `R + 3`. -/
theorem near_slack (c z w : Point) (R : ℝ) (hR : 0 ≤ R) (h1 : |c.1 - z.1| < 2) (h2 : |c.2 - z.2| < 2)
    (hz : sqDist z w ≤ R ^ 2) : sqDist c w ≤ (R + 3) ^ 2 := by
  unfold sqDist at *
  set e1 := c.1 - z.1
  set e2 := c.2 - z.2
  set f1 := z.1 - w.1
  set f2 := z.2 - w.2
  have he : e1 ^ 2 + e2 ^ 2 < 8 := by
    have := sq_lt_sq' (abs_lt.mp h1).1 (abs_lt.mp h1).2
    have := sq_lt_sq' (abs_lt.mp h2).1 (abs_lt.mp h2).2
    nlinarith
  have hc1 : c.1 - w.1 = e1 + f1 := by simp only [e1, f1]; ring
  have hc2 : c.2 - w.2 = e2 + f2 := by simp only [e2, f2]; ring
  rw [hc1, hc2]
  -- Cauchy–Schwarz: (e·f)^2 ≤ |e|^2 |f|^2 < 8 R^2 ≤ 9 R^2
  have hcs : (e1 * f1 + e2 * f2) ^ 2 ≤ (e1 ^ 2 + e2 ^ 2) * (f1 ^ 2 + f2 ^ 2) := by
    nlinarith [sq_nonneg (e1 * f2 - e2 * f1)]
  have hdot : e1 * f1 + e2 * f2 ≤ 3 * R := by
    by_contra h; push Not at h
    have h3 : (3 * R) ^ 2 < (e1 * f1 + e2 * f2) ^ 2 := by
      have : 0 ≤ 3 * R := by linarith
      nlinarith
    have h4 : (e1 ^ 2 + e2 ^ 2) * (f1 ^ 2 + f2 ^ 2) ≤ 8 * R ^ 2 := by
      have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ e1 ^ 2 + e2 ^ 2)
      nlinarith [sq_nonneg R]
    nlinarith
  nlinarith

end P10Cert
