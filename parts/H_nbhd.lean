/-!
# The 18 neighborhoods are analytically resolved
-/

namespace P10Optimality

open P10Cert

/-- unit-coordinate membership in a raw box (bounds in units of `10^-6`) -/
def inBoxR (b : ℤ × ℤ × ℤ × ℤ) (c : Point) : Prop :=
  (b.1 : ℝ) / 1000000 ≤ c.1 ∧ c.1 ≤ (b.2.1 : ℝ) / 1000000 ∧
  (b.2.2.1 : ℝ) / 1000000 ≤ c.2 ∧ c.2 ≤ (b.2.2.2 : ℝ) / 1000000

theorem box_x (lo hi : ℤ) (u : ℝ) (k : ℝ) (x : ℝ) (hlo : (lo : ℝ) / 1000000 ≤ x) (hhi : x ≤ (hi : ℝ) / 1000000)
    (h1 : (hi : ℝ) / 1000000 - u ≤ k) (h2 : u - (lo : ℝ) / 1000000 ≤ k) : |x - u| ≤ k := by
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 4000000 in
/-- **Horizontal profile neighborhoods.** -/
theorem profile_box_H (s : ℝ) (d : ℕ → Point) (hL : LCover s d) (oI tI mI : ℕ)
    (hin : ∀ g < 10, inBoxR (hboxZ oI tI mI g) (d g))
    (hd : 0 < 1 / 3 - 2 * (((oI : ℝ) + 1) / 1000000))
    (hq : 0 < 1 / 3 - ((oI : ℝ) + 1) / 1000000 - ((mI : ℝ) + 1) / 1000000 - 11 / 50)
    (hprof : 4 * ((tI : ℝ) / 1000000) ^ 2 * ((11 / 50) ^ 2 - (1 / 3 - 2 * (((oI : ℝ) + 1) / 1000000)) ^ 2 / 4) <
      (1 / 3 - ((oI : ℝ) + 1) / 1000000 - ((mI : ℝ) + 1) / 1000000 - 11 / 50) ^ 2 *
        (1 / 3 - 2 * (((oI : ℝ) + 1) / 1000000)) ^ 2) :
    rStar ≤ s := by
  have b : ∀ g, g < 10 → inBoxR (hboxZ oI tI mI g) (d g) := hin
  have b0 := b 0 (by norm_num); have b1 := b 1 (by norm_num); have b2 := b 2 (by norm_num)
  have b3 := b 3 (by norm_num); have b4 := b 4 (by norm_num); have b5 := b 5 (by norm_num)
  have b6 := b 6 (by norm_num); have b7 := b 7 (by norm_num); have b8 := b 8 (by norm_num)
  have b9 := b 9 (by norm_num)
  simp only [inBoxR, hboxZ] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  obtain ⟨a0, a1, a2, a3⟩ := b0; obtain ⟨c0, c1, c2, c3⟩ := b1; obtain ⟨e0, e1, e2, e3⟩ := b2
  obtain ⟨f0, f1, f2, f3⟩ := b3; obtain ⟨g0, g1, g2, g3⟩ := b4; obtain ⟨h0, h1, h2, h3⟩ := b5
  obtain ⟨i0, i1, i2, i3⟩ := b6; obtain ⟨j0, j1, j2, j3⟩ := b7; obtain ⟨k0, k1, k2, k3⟩ := b8
  obtain ⟨l0, l1, l2, l3⟩ := b9
  have ho : (0 : ℝ) ≤ oI := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ mI := Nat.cast_nonneg _
  refine profile_H s d hL (((oI : ℝ) + 1) / 1000000) ((tI : ℝ) / 1000000) (((mI : ℝ) + 1) / 1000000)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd hq hprof
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- transposition of the plane -/
def swapP (p : Point) : Point := (p.2, p.1)

theorem tauT_lt (i : ℕ) (hi : i < 10) : tauT i < 10 := by unfold tauT; split_ifs <;> omega
theorem tauT_tauT (i : ℕ) (hi : i < 10) : tauT (tauT i) = i := by unfold tauT; split_ifs <;> omega
theorem tauT_lt9 (i : ℕ) (hi : i < 9) : tauT i < 9 := by unfold tauT; simp only [hi, ↓reduceIte]; omega

theorem sqDist_swapP (p q : Point) : sqDist (swapP p) (swapP q) = sqDist p q := by
  unfold sqDist swapP; ring

theorem swapP_anchor (i : ℕ) (hi : i < 9) : swapP (anchor (tauT i)) = anchor i := by
  unfold swapP anchor tauT
  simp only [hi, ↓reduceIte]
  have h1 : (3 * (i % 3) + i / 3) / 3 = i % 3 := by omega
  have h2 : (3 * (i % 3) + i / 3) % 3 = i / 3 := by omega
  rw [h1, h2]

theorem lcover_swapP (s : ℝ) (d : ℕ → Point) (hL : LCover s d) :
    LCover s (fun i => swapP (d (tauT i))) where
  s_nonneg := hL.s_nonneg
  s_small := hL.s_small
  cov := by
    intro x hx
    obtain ⟨i, hi, hc⟩ := hL.cov (swapP x) ⟨hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩
    refine ⟨tauT i, tauT_lt i hi, ?_⟩
    show sqDist x (swapP (d (tauT (tauT i)))) ≤ s ^ 2
    rw [tauT_tauT i hi, ← sqDist_swapP, show swapP (swapP (d i)) = d i by unfold swapP; simp]
    exact hc
  anc := by
    intro i hi
    rw [← swapP_anchor i hi, sqDist_swapP]
    exact hL.anc _ (tauT_lt9 i hi)
  inQ := by
    intro i hi
    have := hL.inQ (tauT i) (tauT_lt i hi)
    exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩
  E_sep := by
    have h9 : tauT 9 = 9 := by decide
    simp only [h9]
    obtain ⟨a, b, c, e⟩ := hL.E_sep
    exact ⟨c, e, a, b⟩

/-- **Vertical profile neighborhoods** (by transposition). -/
theorem profile_box_V (s : ℝ) (d : ℕ → Point) (hL : LCover s d) (oI tI mI : ℕ)
    (hin : ∀ g < 10, inBoxR (vboxZ oI tI mI g) (d g))
    (hd : 0 < 1 / 3 - 2 * (((oI : ℝ) + 1) / 1000000))
    (hq : 0 < 1 / 3 - ((oI : ℝ) + 1) / 1000000 - ((mI : ℝ) + 1) / 1000000 - 11 / 50)
    (hprof : 4 * ((tI : ℝ) / 1000000) ^ 2 * ((11 / 50) ^ 2 - (1 / 3 - 2 * (((oI : ℝ) + 1) / 1000000)) ^ 2 / 4) <
      (1 / 3 - ((oI : ℝ) + 1) / 1000000 - ((mI : ℝ) + 1) / 1000000 - 11 / 50) ^ 2 *
        (1 / 3 - 2 * (((oI : ℝ) + 1) / 1000000)) ^ 2) :
    rStar ≤ s := by
  apply profile_box_H s _ (lcover_swapP s d hL) oI tI mI _ hd hq hprof
  intro g hg
  have h := hin (tauT g) (tauT_lt g hg)
  unfold vboxZ at h
  rw [tauT_tauT g hg] at h
  unfold inBoxR at h ⊢
  unfold swapP
  exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

end P10Optimality
