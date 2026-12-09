/-!
# Stage D (part 3): the profile lower bound (horizontal orientation)
-/

namespace P10Optimality

/-- reflection in the line `y = 1/2` -/
def reflY (p : Point) : Point := (p.1, 1 - p.2)

/-- relabeling of anchors under `reflY` -/
def sigY (i : ℕ) : ℕ := if i < 9 then 3 * (i / 3) + (2 - i % 3) else i

theorem sigY_lt (i : ℕ) (hi : i < 10) : sigY i < 10 := by
  unfold sigY; split_ifs <;> omega

theorem sigY_sigY (i : ℕ) (hi : i < 10) : sigY (sigY i) = i := by
  unfold sigY; split_ifs <;> omega

theorem sigY_lt9 (i : ℕ) (hi : i < 9) : sigY i < 9 := by
  unfold sigY; simp only [hi, ↓reduceIte]; omega

theorem sqDist_reflY (p q : Point) : sqDist (reflY p) (reflY q) = sqDist p q := by
  unfold sqDist reflY; ring

theorem reflY_anchor (i : ℕ) (hi : i < 9) : reflY (anchor (sigY i)) = anchor i := by
  unfold reflY anchor sigY
  simp only [hi, ↓reduceIte]
  have h1 : (3 * (i / 3) + (2 - i % 3)) / 3 = i / 3 := by omega
  have h2 : (3 * (i / 3) + (2 - i % 3)) % 3 = 2 - i % 3 := by omega
  rw [h1, h2]
  have h3 : i % 3 ≤ 2 := by omega
  simp only [Prod.mk.injEq, true_and]
  rw [Nat.cast_sub h3]; push_cast; ring

theorem lcover_reflY (s : ℝ) (d : ℕ → Point) (hL : LCover s d) :
    LCover s (fun i => reflY (d (sigY i))) where
  s_nonneg := hL.s_nonneg
  s_small := hL.s_small
  cov := by
    intro x hx
    obtain ⟨i, hi, hc⟩ := hL.cov (reflY x) ⟨hx.1, hx.2.1, by unfold reflY; linarith [hx.2.2.2],
      by unfold reflY; linarith [hx.2.2.1]⟩
    refine ⟨sigY i, sigY_lt i hi, ?_⟩
    show sqDist x (reflY (d (sigY (sigY i)))) ≤ s ^ 2
    rw [sigY_sigY i hi, ← sqDist_reflY, show reflY (reflY (d i)) = d i by unfold reflY; simp]
    exact hc
  anc := by
    intro i hi
    rw [← reflY_anchor i hi, sqDist_reflY]
    exact hL.anc _ (sigY_lt9 i hi)
  inQ := by
    intro i hi
    have := hL.inQ (sigY i) (sigY_lt i hi)
    unfold reflY InSquare at *
    simp only
    exact ⟨this.1, this.2.1, by linarith [this.2.2.2], by linarith [this.2.2.1]⟩
  E_sep := by
    have h9 : sigY 9 = 9 := by unfold sigY; simp
    simp only [h9]
    obtain ⟨a, b, c, e⟩ := hL.E_sep
    unfold reflY
    exact ⟨a, b, by linarith, by linarith⟩

/-- the final inequality: `s + 2 sqrt(s² - 1/36) ≥ 1/2` forces `s ≥ rStar` -/
theorem final_ineq (s H H' : ℝ) (hs : 0 ≤ s) (hH : 0 ≤ H) (hH' : 0 ≤ H')
    (h1 : 4 + H ^ 2 ≤ 144 * s ^ 2) (h2 : 4 + H' ^ 2 ≤ 144 * s ^ 2) (h3 : 6 - H - H' ≤ 12 * s) :
    rStar ≤ s := by
  by_contra hlt
  push Not at hlt
  have hr := rStar_sq
  have ha := aC_pos
  have hsum := rStar_add_two_aC
  have hr0 := rStar_pos
  have hs2 : s ^ 2 < rStar ^ 2 := by nlinarith
  have hA : H / 12 < aC := by
    by_contra h; push Not at h
    have : aC ^ 2 ≤ (H / 12) ^ 2 := by nlinarith
    nlinarith
  have hB : H' / 12 < aC := by
    by_contra h; push Not at h
    have : aC ^ 2 ≤ (H' / 12) ^ 2 := by nlinarith
    nlinarith
  linarith

/-- vertical distance between two points of one disk -/
theorem vert_le (p q c : Point) (s : ℝ) (hs : 0 ≤ s) (hp : sqDist p c ≤ s ^ 2) (hq : sqDist q c ≤ s ^ 2) :
    q.2 - p.2 ≤ 2 * s := by
  have := sqDist_le_four q p c s hq hp
  unfold sqDist at this
  have h : (q.2 - p.2) ^ 2 ≤ (2 * s) ^ 2 := by nlinarith [sq_nonneg (q.1 - p.1)]
  exact (abs_le_of_sq_le' (q.2 - p.2) (2 * s) (by linarith) h).2

/-- **Profile lower bound (horizontal orientation).** -/
theorem profile_H (s : ℝ) (d : ℕ → Point) (hL : LCover s d) (o t m : ℝ)
    (hx0 : |(d 0).1 - 1 / 6| ≤ o) (hx3 : |(d 3).1 - 1 / 2| ≤ o) (hx6 : |(d 6).1 - 5 / 6| ≤ o)
    (hy03 : |(d 3).2 - (d 0).2| ≤ 2 * t) (hy36 : |(d 6).2 - (d 3).2| ≤ 2 * t)
    (hx2 : |(d 2).1 - 1 / 6| ≤ o) (hx5 : |(d 5).1 - 1 / 2| ≤ o) (hx8 : |(d 8).1 - 5 / 6| ≤ o)
    (hy25 : |(d 5).2 - (d 2).2| ≤ 2 * t) (hy58 : |(d 8).2 - (d 5).2| ≤ 2 * t)
    (hm1 : |(d 1).1| ≤ m) (hm9 : |(d 9).1 - 1 / 3| ≤ m) (hm4 : |(d 4).1 - 2 / 3| ≤ m)
    (hm7 : |(d 7).1 - 1| ≤ m) (hd : 0 < 1 / 3 - 2 * o) (hq : 0 < 1 / 3 - o - m - 11 / 50)
    (hprof : 4 * t ^ 2 * ((11 / 50) ^ 2 - (1 / 3 - 2 * o) ^ 2 / 4) < (1 / 3 - o - m - 11 / 50) ^ 2 * (1 / 3 - 2 * o) ^ 2) :
    rStar ≤ s := by
  have hs0 := hL.s_nonneg
  obtain ⟨x1, x2, h0, h1, h2, h3, hh0, hh1, hh2, hh3, hH, hp0, hp1, hp2, hp3⟩ :=
    bottom_side s d hL o t m hx0 hx3 hx6 hy03 hy36 hm1 hm9 hm4 hm7 hd hq hprof
  set d' : ℕ → Point := fun i => reflY (d (sigY i)) with hd'
  have e0 : sigY 0 = 2 := by decide
  have e1 : sigY 1 = 1 := by decide
  have e3 : sigY 3 = 5 := by decide
  have e4 : sigY 4 = 4 := by decide
  have e6 : sigY 6 = 8 := by decide
  have e7 : sigY 7 = 7 := by decide
  have e9 : sigY 9 = 9 := by decide
  have hL' := lcover_reflY s d hL
  obtain ⟨y1, y2, k0, k1, k2, k3, hk0, hk1, hk2, hk3, hK, hq0, hq1, hq2, hq3⟩ :=
    bottom_side s d' hL' o t m (by simp only [hd', e0, reflY]; exact hx2) (by simp only [hd', e3, reflY]; exact hx5)
      (by simp only [hd', e6, reflY]; exact hx8)
      (by simp only [hd', e0, e3, reflY]; rw [show (1 - (d 5).2) - (1 - (d 2).2) = -((d 5).2 - (d 2).2) by ring,
        abs_neg]; exact hy25)
      (by simp only [hd', e3, e6, reflY]; rw [show (1 - (d 8).2) - (1 - (d 5).2) = -((d 8).2 - (d 5).2) by ring,
        abs_neg]; exact hy58)
      (by simp only [hd', e1, reflY]; exact hm1) (by simp only [hd', e9, reflY]; exact hm9)
      (by simp only [hd', e4, reflY]; exact hm4)
      (by simp only [hd', e7, reflY]; exact hm7) hd hq hprof
  -- reflected points back in the original disks
  have back : ∀ (p : Point) (i : ℕ), sigY i = i → sqDist p (d' i) ≤ s ^ 2 → sqDist (reflY p) (d i) ≤ s ^ 2 := by
    intro p i hi hp
    simp only [hd', hi] at hp
    rw [← sqDist_reflY, show reflY (reflY (d i)) = d i by unfold reflY; simp] at hp
    exact hp
  have g0 := vert_le _ _ _ s hs0 hp0 (back _ 1 e1 hq0)
  have g1 := vert_le _ _ _ s hs0 hp1 (back _ 9 e9 hq1)
  have g2 := vert_le _ _ _ s hs0 hp2 (back _ 4 e4 hq2)
  have g3 := vert_le _ _ _ s hs0 hp3 (back _ 7 e7 hq3)
  simp only [reflY] at g0 g1 g2 g3
  exact final_ineq s (h0 + 2 * h1 + 2 * h2 + h3) (k0 + 2 * k1 + 2 * k2 + k3) hs0 (by linarith)
    (by linarith) hH hK (by linarith)

end P10Optimality
