/-!
# Stage D (part 2): the bottom side of a labeled cover in an H-profile neighborhood
-/

namespace P10Optimality

open Filter Topology

theorem anc0 : anchor 0 = (0, 0) := by simp [anchor]
theorem anc1 : anchor 1 = (0, 1/2) := by simp [anchor]
theorem anc2 : anchor 2 = (0, 1) := by norm_num [anchor]
theorem anc3 : anchor 3 = (1/2, 0) := by norm_num [anchor]
theorem anc4 : anchor 4 = (1/2, 1/2) := by norm_num [anchor]
theorem anc5 : anchor 5 = (1/2, 1) := by norm_num [anchor]
theorem anc6 : anchor 6 = (1, 0) := by norm_num [anchor]
theorem anc7 : anchor 7 = (1, 1/2) := by norm_num [anchor]
theorem anc8 : anchor 8 = (1, 1) := by norm_num [anchor]

/-- coordinates of points of the disk of center `k < 9` -/
theorem disk_box (s : ℝ) (d : ℕ → Point) (hL : LCover s d) (k : ℕ) (hk : k < 9) (p : Point)
    (hp : sqDist p (d k) ≤ s ^ 2) :
    (anchor k).1 - 2 * s ≤ p.1 ∧ p.1 ≤ (anchor k).1 + 2 * s ∧
    (anchor k).2 - 2 * s ≤ p.2 ∧ p.2 ≤ (anchor k).2 + 2 * s :=
  near_anchor' s hL.s_nonneg p (d k) (anchor k) hp (hL.anc k hk)

/-- the extra disk does not reach the boundary -/
theorem disk_E (s : ℝ) (d : ℕ → Point) (hL : LCover s d) (p : Point) (hp : sqDist p (d 9) ≤ s ^ 2) :
    0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 := by
  obtain ⟨e1, e2, e3, e4⟩ := hL.E_sep
  have hs := hL.s_nonneg
  unfold sqDist at hp
  have a1 := abs_le_of_sq_le' (p.1 - (d 9).1) s hs (by nlinarith [sq_nonneg (p.2 - (d 9).2)])
  have a2 := abs_le_of_sq_le' (p.2 - (d 9).2) s hs (by nlinarith [sq_nonneg (p.1 - (d 9).1)])
  refine ⟨by linarith [a1.1], by linarith [a1.2], by linarith [a2.1], by linarith [a2.2]⟩

/-- a point of the square at height `< 1/2` is covered by a bottom or middle disk;
precisely, if it is moreover outside the disks of `d 0`, `d 3`, `d 6`, it is covered by one of
`d 1`, `d 4`, `d 7`, `d 9` -/
theorem low_cover (s : ℝ) (d : ℕ → Point) (hL : LCover s d) (p : Point) (hp : InSquare p)
    (hy : p.2 < 1 / 2) :
    ∃ i < 10, (i = 0 ∨ i = 3 ∨ i = 6 ∨ i = 1 ∨ i = 4 ∨ i = 7 ∨ i = 9) ∧ sqDist p (d i) ≤ s ^ 2 := by
  obtain ⟨i, hi, hc⟩ := hL.cov p hp
  have hs := hL.s_small
  refine ⟨i, hi, ?_, hc⟩
  interval_cases i <;> simp only [true_or, or_true, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat] <;>
    (first
      | (have := disk_box s d hL 2 (by norm_num) p hc; rw [anc2] at this; simp at this; linarith [this.2.2.1])
      | (have := disk_box s d hL 5 (by norm_num) p hc; rw [anc5] at this; simp at this; linarith [this.2.2.1])
      | (have := disk_box s d hL 8 (by norm_num) p hc; rw [anc8] at this; simp at this; linarith [this.2.2.1]))

/-- the bottom side is covered by the three bottom disks -/
theorem bottom_cov (s : ℝ) (d : ℕ → Point) (hL : LCover s d) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    sqDist (x, 0) (d 0) ≤ s ^ 2 ∨ sqDist (x, 0) (d 3) ≤ s ^ 2 ∨ sqDist (x, 0) (d 6) ≤ s ^ 2 := by
  have hs := hL.s_small
  have hs0 := hL.s_nonneg
  obtain ⟨i, _, hi, hc⟩ := low_cover s d hL (x, 0) ⟨h0, h1, le_refl _, by norm_num⟩ (by norm_num)
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr hc)
  · obtain ⟨_, _, h3, _⟩ := disk_box s d hL 1 (by norm_num) _ hc
    rw [anc1] at h3; simp only at h3; linarith
  · obtain ⟨_, _, h3, _⟩ := disk_box s d hL 4 (by norm_num) _ hc
    rw [anc4] at h3; simp only at h3; linarith
  · obtain ⟨_, _, h3, _⟩ := disk_box s d hL 7 (by norm_num) _ hc
    rw [anc7] at h3; simp only at h3; linarith
  · obtain ⟨_, _, h3, _⟩ := disk_E s d hL _ hc
    simp only at h3; linarith

theorem ev_lt (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ :=
  Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hδ)

theorem ev_cont_lt (f : ℝ → ℝ) (hf : Continuous f) (b : ℝ) (h : f 0 < b) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε < b :=
  (hf.continuousAt.eventually_lt continuousAt_const h).filter_mono nhdsWithin_le_nhds

theorem ev_cont_gt (f : ℝ → ℝ) (hf : Continuous f) (b : ℝ) (h : b < f 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), b < f ε :=
  (continuousAt_const.eventually_lt hf.continuousAt h).filter_mono nhdsWithin_le_nhds

/-- the top of the left chord of the bottom-left disk is covered by the middle-left disk -/
theorem left_top (s : ℝ) (d : ℕ → Point) (hL : LCover s d) :
    ∃ h0 : ℝ, 0 ≤ h0 ∧ sqDist (0, h0) (d 0) ≤ s ^ 2 ∧ sqDist (0, h0) (d 1) ≤ s ^ 2 := by
  have hs := hL.s_small
  have hs0 := hL.s_nonneg
  have h00 := hL.anc 0 (by norm_num); rw [anc0] at h00
  have hc : (0 - (d 0).1) ^ 2 ≤ s ^ 2 := by unfold sqDist at h00; simp at h00; nlinarith
  obtain ⟨hon, hout⟩ := chord_top s 0 (d 0) hc
  set h0 := (d 0).2 + Real.sqrt (s ^ 2 - (0 - (d 0).1) ^ 2) with hh0
  have hy0 : 0 ≤ (d 0).2 := (hL.inQ 0 (by norm_num)).2.2.1
  have hpos : 0 ≤ h0 := by have := Real.sqrt_nonneg (s ^ 2 - (0 - (d 0).1) ^ 2); linarith
  have hup : h0 ≤ 2 * s := by
    obtain ⟨_, _, _, h4⟩ := disk_box s d hL 0 (by norm_num) (0, h0) hon.le
    rw [anc0] at h4; simpa using h4
  refine ⟨h0, hpos, hon.le, ?_⟩
  obtain ⟨c, hc', hcov⟩ := limit_cover (0, h0) (0, 1) (s ^ 2) [d 1] (by
    filter_upwards [self_mem_nhdsWithin, ev_lt (1 / 2 - 2 * s) (by linarith)] with ε hε hε'
    have hε0 : 0 < ε := hε
    set p := mv (0, h0) (0, 1) ε with hp
    have hp1 : p.1 = 0 := by simp [hp, mv]
    have hp2 : p.2 = h0 + ε := by simp [hp, mv]
    obtain ⟨i, _, hi, hci⟩ := low_cover s d hL p ⟨by rw [hp1], by rw [hp1]; norm_num, by rw [hp2]; linarith,
      by rw [hp2]; linarith⟩ (by rw [hp2]; linarith)
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hci (not_le.mpr (hout ε hε0))
    · obtain ⟨h1, _⟩ := disk_box s d hL 3 (by norm_num) p hci; rw [anc3, hp1] at h1; simp at h1; linarith
    · obtain ⟨h1, _⟩ := disk_box s d hL 6 (by norm_num) p hci; rw [anc6, hp1] at h1; simp at h1; linarith
    · exact ⟨d 1, List.mem_singleton_self _, hci⟩
    · obtain ⟨h1, _⟩ := disk_box s d hL 4 (by norm_num) p hci; rw [anc4, hp1] at h1; simp at h1; linarith
    · obtain ⟨h1, _⟩ := disk_box s d hL 7 (by norm_num) p hci; rw [anc7, hp1] at h1; simp at h1; linarith
    · obtain ⟨h1, _⟩ := disk_E s d hL p hci; rw [hp1] at h1; linarith)
  rw [List.mem_singleton.mp hc'] at hcov; exact hcov

/-- the top of the right chord of the bottom-right disk is covered by the middle-right disk -/
theorem right_top (s : ℝ) (d : ℕ → Point) (hL : LCover s d) :
    ∃ h3 : ℝ, 0 ≤ h3 ∧ sqDist (1, h3) (d 6) ≤ s ^ 2 ∧ sqDist (1, h3) (d 7) ≤ s ^ 2 := by
  have hs := hL.s_small
  have hs0 := hL.s_nonneg
  have h60 := hL.anc 6 (by norm_num); rw [anc6] at h60
  have hc : (1 - (d 6).1) ^ 2 ≤ s ^ 2 := by unfold sqDist at h60; simp at h60; nlinarith
  obtain ⟨hon, hout⟩ := chord_top s 1 (d 6) hc
  set h3 := (d 6).2 + Real.sqrt (s ^ 2 - (1 - (d 6).1) ^ 2) with hh3
  have hy0 : 0 ≤ (d 6).2 := (hL.inQ 6 (by norm_num)).2.2.1
  have hpos : 0 ≤ h3 := by have := Real.sqrt_nonneg (s ^ 2 - (1 - (d 6).1) ^ 2); linarith
  have hup : h3 ≤ 2 * s := by
    obtain ⟨_, _, _, h4⟩ := disk_box s d hL 6 (by norm_num) (1, h3) hon.le
    rw [anc6] at h4; simpa using h4
  refine ⟨h3, hpos, hon.le, ?_⟩
  obtain ⟨c, hc', hcov⟩ := limit_cover (1, h3) (0, 1) (s ^ 2) [d 7] (by
    filter_upwards [self_mem_nhdsWithin, ev_lt (1 / 2 - 2 * s) (by linarith)] with ε hε hε'
    have hε0 : 0 < ε := hε
    set p := mv (1, h3) (0, 1) ε with hp
    have hp1 : p.1 = 1 := by simp [hp, mv]
    have hp2 : p.2 = h3 + ε := by simp [hp, mv]
    obtain ⟨i, _, hi, hci⟩ := low_cover s d hL p ⟨by rw [hp1]; norm_num, by rw [hp1], by rw [hp2]; linarith,
      by rw [hp2]; linarith⟩ (by rw [hp2]; linarith)
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨_, h1, _⟩ := disk_box s d hL 0 (by norm_num) p hci; rw [anc0, hp1] at h1; simp at h1; linarith
    · obtain ⟨_, h1, _⟩ := disk_box s d hL 3 (by norm_num) p hci; rw [anc3, hp1] at h1; simp at h1; linarith
    · exact absurd hci (not_le.mpr (hout ε hε0))
    · obtain ⟨_, h1, _⟩ := disk_box s d hL 1 (by norm_num) p hci; rw [anc1, hp1] at h1; simp at h1; linarith
    · obtain ⟨_, h1, _⟩ := disk_box s d hL 4 (by norm_num) p hci; rw [anc4, hp1] at h1; simp at h1; linarith
    · exact ⟨d 7, List.mem_singleton_self _, hci⟩
    · obtain ⟨_, h1, _⟩ := disk_E s d hL p hci; rw [hp1] at h1; linarith)
  rw [List.mem_singleton.mp hc'] at hcov; exact hcov

/-- the horizontal offset of the upper intersection point is less than `q` -/
theorem offset_bound (s o t m μ dx dy : ℝ) (hs : s < 11 / 50) (hs0 : 0 ≤ s)
    (hd : 0 < 1 / 3 - 2 * o) (hdx : 1 / 3 - 2 * o ≤ dx) (hdy : |dy| ≤ 2 * t)
    (hprof : 4 * t ^ 2 * ((11 / 50) ^ 2 - (1 / 3 - 2 * o) ^ 2 / 4) < (1 / 3 - o - m - 11 / 50) ^ 2 * (1 / 3 - 2 * o) ^ 2)
    (hq : 0 < 1 / 3 - o - m - 11 / 50)
    (hμ : μ ^ 2 * (dx ^ 2 + dy ^ 2) = s ^ 2 - (dx ^ 2 + dy ^ 2) / 4) :
    |μ * dy| < 1 / 3 - o - m - 11 / 50 := by
  set dd := 1 / 3 - 2 * o
  set q := 1 / 3 - o - m - 11 / 50
  have hdd2 : dd ^ 2 ≤ dx ^ 2 + dy ^ 2 := by nlinarith [sq_nonneg dy]
  have hμ2 : 0 ≤ μ ^ 2 := sq_nonneg μ
  have h1 : μ ^ 2 * dd ^ 2 < (11 / 50) ^ 2 - dd ^ 2 / 4 := by
    have : μ ^ 2 * dd ^ 2 ≤ μ ^ 2 * (dx ^ 2 + dy ^ 2) := mul_le_mul_of_nonneg_left hdd2 hμ2
    nlinarith
  have hdy2 : dy ^ 2 ≤ 4 * t ^ 2 := by
    have := abs_le.mp hdy
    nlinarith [this.1, this.2]
  have ht2 : 0 ≤ 4 * t ^ 2 := by positivity
  have h2 : 4 * t ^ 2 * (μ ^ 2 * dd ^ 2) ≤ 4 * t ^ 2 * ((11 / 50) ^ 2 - dd ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left h1.le ht2
  have h3 : (4 * t ^ 2 * μ ^ 2) * dd ^ 2 < q ^ 2 * dd ^ 2 := by nlinarith
  have hdd0 : 0 < dd ^ 2 := by positivity
  have h4 : 4 * t ^ 2 * μ ^ 2 < q ^ 2 := lt_of_mul_lt_mul_right h3 hdd0.le
  have h5 : (μ * dy) ^ 2 < q ^ 2 := by
    have : (μ * dy) ^ 2 = μ ^ 2 * dy ^ 2 := by ring
    rw [this]; nlinarith [mul_le_mul_of_nonneg_left hdy2 hμ2]
  exact abs_lt_of_sq_lt_sq' h5 hq.le |> fun h => abs_lt.mpr h

set_option maxHeartbeats 2000000 in
/-- the upper intersection of the two left bottom disks is covered by the extra disk -/
theorem mid_left (s : ℝ) (d : ℕ → Point) (hL : LCover s d) (o t m : ℝ)
    (hx0 : |(d 0).1 - 1 / 6| ≤ o) (hx3 : |(d 3).1 - 1 / 2| ≤ o) (hy : |(d 3).2 - (d 0).2| ≤ 2 * t)
    (hm1 : |(d 1).1| ≤ m) (hm4 : |(d 4).1 - 2 / 3| ≤ m)
    (hm7 : |(d 7).1 - 1| ≤ m) (hd : 0 < 1 / 3 - 2 * o) (hq : 0 < 1 / 3 - o - m - 11 / 50)
    (hprof : 4 * t ^ 2 * ((11 / 50) ^ 2 - (1 / 3 - 2 * o) ^ 2 / 4) < (1 / 3 - o - m - 11 / 50) ^ 2 * (1 / 3 - 2 * o) ^ 2) :
    ∃ L : Point, 0 ≤ L.2 ∧ sqDist L (d 0) ≤ s ^ 2 ∧ sqDist L (d 3) ≤ s ^ 2 ∧ sqDist L (d 9) ≤ s ^ 2 := by
  have hs := hL.s_small
  have hs0 := hL.s_nonneg
  have hA0 := hL.anc 0 (by norm_num); rw [anc0] at hA0
  have hA3 := hL.anc 3 (by norm_num); rw [anc3] at hA3
  obtain ⟨B, hB0, hB3⟩ := trans_point s 0 (1 / 2) (by norm_num) (d 0) (d 3) hA0 hA3 (by
    intro x hx0' hx1'
    rcases bottom_cov s d hL x hx0' (by linarith) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      obtain ⟨h1, _⟩ := disk_box s d hL 6 (by norm_num) _ h; rw [anc6] at h1; simp at h1; linarith)
  have hx0' := abs_le.mp hx0
  have hx3' := abs_le.mp hx3
  have hdx : 0 < (d 3).1 - (d 0).1 := by linarith
  have hl : ((d 3).1 - (d 0).1) ^ 2 + ((d 3).2 - (d 0).2) ^ 2 ≤ 4 * s ^ 2 := by
    have := sqDist_le_four (d 0) (d 3) (B, 0) s (by rw [sqDist_comm]; exact hB0) (by rw [sqDist_comm]; exact hB3)
    unfold sqDist at this; nlinarith [this]
  obtain ⟨μ, hμ0, hμl, hLc, hLc', hout, hout'⟩ := circ_upper s (d 0) (d 3) hdx hl
  set L : Point := (((d 0).1 + (d 3).1) / 2 - μ * ((d 3).2 - (d 0).2),
    ((d 0).2 + (d 3).2) / 2 + μ * ((d 3).1 - (d 0).1)) with hLdef
  have hy0 : 0 ≤ (d 0).2 := (hL.inQ 0 (by norm_num)).2.2.1
  have hy3 : 0 ≤ (d 3).2 := (hL.inQ 3 (by norm_num)).2.2.1
  have hLy : 0 ≤ L.2 := by simp only [hLdef]; nlinarith [mul_nonneg hμ0 hdx.le]
  obtain ⟨_, hL1a, _, hL2a⟩ := disk_box s d hL 0 (by norm_num) L hLc.le
  obtain ⟨hL1b, _, _, _⟩ := disk_box s d hL 3 (by norm_num) L hLc'.le
  rw [anc0] at hL1a hL2a; rw [anc3] at hL1b
  simp only at hL1a hL2a hL1b
  refine ⟨L, hLy, hLc.le, hLc'.le, ?_⟩
  obtain ⟨c, hcC, hcov⟩ := limit_cover L (-((d 3).2 - (d 0).2), (d 3).1 - (d 0).1) (s ^ 2)
      [d 1, d 4, d 7, d 9] (by
    have hf1 : Continuous fun ε : ℝ => (mv L (-((d 3).2 - (d 0).2), (d 3).1 - (d 0).1) ε).1 := by
      unfold mv; fun_prop
    have hf2 : Continuous fun ε : ℝ => (mv L (-((d 3).2 - (d 0).2), (d 3).1 - (d 0).1) ε).2 := by
      unfold mv; fun_prop
    filter_upwards [self_mem_nhdsWithin, ev_cont_gt _ hf1 0 (by simp [mv]; linarith),
      ev_cont_lt _ hf1 (1 / 2) (by simp [mv]; linarith), ev_cont_lt _ hf2 (1 / 2) (by simp [mv]; linarith)]
      with ε hε h1 h2 h3
    have hε0 : 0 < ε := hε
    set p := mv L (-((d 3).2 - (d 0).2), (d 3).1 - (d 0).1) ε with hp
    have hp2 : 0 ≤ p.2 := by simp only [hp, mv]; nlinarith [mul_pos hε0 hdx]
    obtain ⟨i, _, hi, hci⟩ := low_cover s d hL p ⟨h1.le, by linarith, hp2, by linarith⟩ h3
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hci (not_le.mpr (hout ε hε0))
    · exact absurd hci (not_le.mpr (hout' ε hε0))
    · obtain ⟨h4, _⟩ := disk_box s d hL 6 (by norm_num) p hci; rw [anc6] at h4; simp at h4; linarith
    · exact ⟨d 1, by simp, hci⟩
    · exact ⟨d 4, by simp, hci⟩
    · exact ⟨d 7, by simp, hci⟩
    · exact ⟨d 9, by simp, hci⟩)
  -- profile matching
  have hoff := offset_bound s o t m μ ((d 3).1 - (d 0).1) ((d 3).2 - (d 0).2) hs hs0 hd (by linarith) hy
    hprof hq hμl
  have hoff' := abs_lt.mp hoff
  have hLx1 : L.1 < 2 / 3 - m - 11 / 50 := by simp only [hLdef]; linarith
  have hLx0 : m + 11 / 50 < L.1 := by simp only [hLdef]; linarith
  have far : ∀ c' : Point, 11 / 50 < |L.1 - c'.1| → ¬ sqDist L c' ≤ s ^ 2 := by
    intro c' hfar hcov'
    unfold sqDist at hcov'
    have : (11 / 50) ^ 2 < (L.1 - c'.1) ^ 2 := by
      have := sq_lt_sq' (by linarith [abs_nonneg (L.1 - c'.1), neg_abs_le (L.1 - c'.1)]) hfar
      rwa [sq_abs] at this
    nlinarith [sq_nonneg (L.2 - c'.2)]
  have hm1' := abs_le.mp hm1
  have hm4' := abs_le.mp hm4
  have hm7' := abs_le.mp hm7
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcC
  rcases hcC with rfl | rfl | rfl | rfl
  · exact absurd hcov (far _ (by rw [abs_of_pos (by linarith)]; linarith))
  · exact absurd hcov (far _ (by rw [abs_of_neg (by linarith)]; linarith))
  · exact absurd hcov (far _ (by rw [abs_of_neg (by linarith)]; linarith))
  · exact hcov

set_option maxHeartbeats 2000000 in
/-- the upper intersection of the two right bottom disks is covered by the centre-anchor disk -/
theorem mid_right (s : ℝ) (d : ℕ → Point) (hL : LCover s d) (o t m : ℝ)
    (hx0 : |(d 3).1 - 1 / 2| ≤ o) (hx3 : |(d 6).1 - 5 / 6| ≤ o) (hy : |(d 6).2 - (d 3).2| ≤ 2 * t)
    (hm1 : |(d 1).1| ≤ m) (hm4 : |(d 9).1 - 1 / 3| ≤ m)
    (hm7 : |(d 7).1 - 1| ≤ m) (hd : 0 < 1 / 3 - 2 * o) (hq : 0 < 1 / 3 - o - m - 11 / 50)
    (hprof : 4 * t ^ 2 * ((11 / 50) ^ 2 - (1 / 3 - 2 * o) ^ 2 / 4) < (1 / 3 - o - m - 11 / 50) ^ 2 * (1 / 3 - 2 * o) ^ 2) :
    ∃ L : Point, 0 ≤ L.2 ∧ sqDist L (d 3) ≤ s ^ 2 ∧ sqDist L (d 6) ≤ s ^ 2 ∧ sqDist L (d 4) ≤ s ^ 2 := by
  have hs := hL.s_small
  have hs0 := hL.s_nonneg
  have hA0 := hL.anc 3 (by norm_num); rw [anc3] at hA0
  have hA3 := hL.anc 6 (by norm_num); rw [anc6] at hA3
  obtain ⟨B, hB0, hB3⟩ := trans_point s (1 / 2) 1 (by norm_num) (d 3) (d 6) hA0 hA3 (by
    intro x hx0' hx1'
    rcases bottom_cov s d hL x (by linarith) hx1' with h | h | h
    · exfalso
      obtain ⟨_, h1, _⟩ := disk_box s d hL 0 (by norm_num) _ h; rw [anc0] at h1; simp at h1; linarith
    · exact Or.inl h
    · exact Or.inr h)
  have hx0' := abs_le.mp hx0
  have hx3' := abs_le.mp hx3
  have hdx : 0 < (d 6).1 - (d 3).1 := by linarith
  have hl : ((d 6).1 - (d 3).1) ^ 2 + ((d 6).2 - (d 3).2) ^ 2 ≤ 4 * s ^ 2 := by
    have := sqDist_le_four (d 3) (d 6) (B, 0) s (by rw [sqDist_comm]; exact hB0) (by rw [sqDist_comm]; exact hB3)
    unfold sqDist at this; nlinarith [this]
  obtain ⟨μ, hμ0, hμl, hLc, hLc', hout, hout'⟩ := circ_upper s (d 3) (d 6) hdx hl
  set L : Point := (((d 3).1 + (d 6).1) / 2 - μ * ((d 6).2 - (d 3).2),
    ((d 3).2 + (d 6).2) / 2 + μ * ((d 6).1 - (d 3).1)) with hLdef
  have hy0 : 0 ≤ (d 3).2 := (hL.inQ 3 (by norm_num)).2.2.1
  have hy3 : 0 ≤ (d 6).2 := (hL.inQ 6 (by norm_num)).2.2.1
  have hLy : 0 ≤ L.2 := by simp only [hLdef]; nlinarith [mul_nonneg hμ0 hdx.le]
  obtain ⟨_, hL1a, _, hL2a⟩ := disk_box s d hL 3 (by norm_num) L hLc.le
  obtain ⟨hL1b, _, _, _⟩ := disk_box s d hL 6 (by norm_num) L hLc'.le
  rw [anc3] at hL1a hL2a; rw [anc6] at hL1b
  simp only at hL1a hL2a hL1b
  refine ⟨L, hLy, hLc.le, hLc'.le, ?_⟩
  obtain ⟨c, hcC, hcov⟩ := limit_cover L (-((d 6).2 - (d 3).2), (d 6).1 - (d 3).1) (s ^ 2)
      [d 1, d 9, d 7, d 4] (by
    have hf1 : Continuous fun ε : ℝ => (mv L (-((d 6).2 - (d 3).2), (d 6).1 - (d 3).1) ε).1 := by
      unfold mv; fun_prop
    have hf2 : Continuous fun ε : ℝ => (mv L (-((d 6).2 - (d 3).2), (d 6).1 - (d 3).1) ε).2 := by
      unfold mv; fun_prop
    filter_upwards [self_mem_nhdsWithin, ev_cont_gt _ hf1 (1 / 2) (by simp [mv]; linarith),
      ev_cont_lt _ hf1 1 (by simp [mv]; linarith), ev_cont_lt _ hf2 (1 / 2) (by simp [mv]; linarith)]
      with ε hε h1 h2 h3
    have hε0 : 0 < ε := hε
    set p := mv L (-((d 6).2 - (d 3).2), (d 6).1 - (d 3).1) ε with hp
    have hp2 : 0 ≤ p.2 := by simp only [hp, mv]; nlinarith [mul_pos hε0 hdx]
    obtain ⟨i, _, hi, hci⟩ := low_cover s d hL p ⟨by linarith, h2.le, hp2, by linarith⟩ h3
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨_, h4, _⟩ := disk_box s d hL 0 (by norm_num) p hci; rw [anc0] at h4; simp at h4; linarith
    · exact absurd hci (not_le.mpr (hout ε hε0))
    · exact absurd hci (not_le.mpr (hout' ε hε0))
    · exact ⟨d 1, by simp, hci⟩
    · exact ⟨d 4, by simp, hci⟩
    · exact ⟨d 7, by simp, hci⟩
    · exact ⟨d 9, by simp, hci⟩)
  -- profile matching
  have hoff := offset_bound s o t m μ ((d 6).1 - (d 3).1) ((d 6).2 - (d 3).2) hs hs0 hd (by linarith) hy
    hprof hq hμl
  have hoff' := abs_lt.mp hoff
  have hLx1 : L.1 < 1 - m - 11 / 50 := by simp only [hLdef]; linarith
  have hLx0 : 1 / 3 + m + 11 / 50 < L.1 := by simp only [hLdef]; linarith
  have far : ∀ c' : Point, 11 / 50 < |L.1 - c'.1| → ¬ sqDist L c' ≤ s ^ 2 := by
    intro c' hfar hcov'
    unfold sqDist at hcov'
    have : (11 / 50) ^ 2 < (L.1 - c'.1) ^ 2 := by
      have := sq_lt_sq' (by linarith [abs_nonneg (L.1 - c'.1), neg_abs_le (L.1 - c'.1)]) hfar
      rwa [sq_abs] at this
    nlinarith [sq_nonneg (L.2 - c'.2)]
  have hm1' := abs_le.mp hm1
  have hm4' := abs_le.mp hm4
  have hm7' := abs_le.mp hm7
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcC
  rcases hcC with rfl | rfl | rfl | rfl
  · exact absurd hcov (far _ (by rw [abs_of_pos (by linarith)]; linarith))
  · exact absurd hcov (far _ (by rw [abs_of_pos (by linarith)]; linarith))
  · exact absurd hcov (far _ (by rw [abs_of_neg (by linarith)]; linarith))
  · exact hcov

/-- transition points on the bottom side -/
theorem trans_B (s : ℝ) (d : ℕ → Point) (hL : LCover s d) :
    (∃ B : ℝ, sqDist (B, 0) (d 0) ≤ s ^ 2 ∧ sqDist (B, 0) (d 3) ≤ s ^ 2) ∧
    (∃ B : ℝ, sqDist (B, 0) (d 3) ≤ s ^ 2 ∧ sqDist (B, 0) (d 6) ≤ s ^ 2) := by
  have hs := hL.s_small
  have hs0 := hL.s_nonneg
  have hA0 := hL.anc 0 (by norm_num); rw [anc0] at hA0
  have hA3 := hL.anc 3 (by norm_num); rw [anc3] at hA3
  have hA6 := hL.anc 6 (by norm_num); rw [anc6] at hA6
  constructor
  · exact trans_point s 0 (1 / 2) (by norm_num) (d 0) (d 3) hA0 hA3 (by
      intro x hx0' hx1'
      rcases bottom_cov s d hL x hx0' (by linarith) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        obtain ⟨h1, _⟩ := disk_box s d hL 6 (by norm_num) _ h; rw [anc6] at h1; simp at h1; linarith)
  · exact trans_point s (1 / 2) 1 (by norm_num) (d 3) (d 6) hA3 hA6 (by
      intro x hx0' hx1'
      rcases bottom_cov s d hL x (by linarith) hx1' with h | h | h
      · exfalso
        obtain ⟨_, h1, _⟩ := disk_box s d hL 0 (by norm_num) _ h; rw [anc0] at h1; simp at h1; linarith
      · exact Or.inl h
      · exact Or.inr h)

/-- **Twelve-edge inequality.** -/
theorem twelve_edge (s : ℝ) (c0 c3 c6 L1 L2 : Point) (B1 B2 h0 h3 : ℝ)
    (e0 : sqDist (0, 0) c0 ≤ s ^ 2) (e1 : sqDist (B1, 0) c0 ≤ s ^ 2) (e2 : sqDist (B1, 0) c3 ≤ s ^ 2)
    (e3 : sqDist (B2, 0) c3 ≤ s ^ 2) (e4 : sqDist (B2, 0) c6 ≤ s ^ 2) (e5 : sqDist (1, 0) c6 ≤ s ^ 2)
    (f0 : sqDist (0, h0) c0 ≤ s ^ 2) (f1 : sqDist L1 c0 ≤ s ^ 2) (f2 : sqDist L1 c3 ≤ s ^ 2)
    (f3 : sqDist L2 c3 ≤ s ^ 2) (f4 : sqDist L2 c6 ≤ s ^ 2) (f5 : sqDist (1, h3) c6 ≤ s ^ 2) :
    4 + (h0 + 2 * L1.2 + 2 * L2.2 + h3) ^ 2 ≤ 144 * s ^ 2 := by
  have ha := cs12 ![c0.1 - 0, B1 - c0.1, c3.1 - B1, B2 - c3.1, c6.1 - B2, 1 - c6.1,
    c0.1 - 0, L1.1 - c0.1, c3.1 - L1.1, L2.1 - c3.1, c6.1 - L2.1, 1 - c6.1]
  have hb := cs12 ![c0.2, c0.2, c3.2, c3.2, c6.2, c6.2,
    h0 - c0.2, L1.2 - c0.2, L1.2 - c3.2, L2.2 - c3.2, L2.2 - c6.2, h3 - c6.2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at ha hb
  unfold sqDist at e0 e1 e2 e3 e4 e5 f0 f1 f2 f3 f4 f5
  simp only at e0 e1 e2 e3 e4 e5 f0 f1 f2 f3 f4 f5
  nlinarith [ha, hb]

/-- **Bottom side.** -/
theorem bottom_side (s : ℝ) (d : ℕ → Point) (hL : LCover s d) (o t m : ℝ)
    (hx0 : |(d 0).1 - 1 / 6| ≤ o) (hx3 : |(d 3).1 - 1 / 2| ≤ o) (hx6 : |(d 6).1 - 5 / 6| ≤ o)
    (hy03 : |(d 3).2 - (d 0).2| ≤ 2 * t) (hy36 : |(d 6).2 - (d 3).2| ≤ 2 * t)
    (hm1 : |(d 1).1| ≤ m) (hm9 : |(d 9).1 - 1 / 3| ≤ m) (hm4 : |(d 4).1 - 2 / 3| ≤ m)
    (hm7 : |(d 7).1 - 1| ≤ m) (hd : 0 < 1 / 3 - 2 * o) (hq : 0 < 1 / 3 - o - m - 11 / 50)
    (hprof : 4 * t ^ 2 * ((11 / 50) ^ 2 - (1 / 3 - 2 * o) ^ 2 / 4) < (1 / 3 - o - m - 11 / 50) ^ 2 * (1 / 3 - 2 * o) ^ 2) :
    ∃ x1 x2 h0 h1 h2 h3 : ℝ, 0 ≤ h0 ∧ 0 ≤ h1 ∧ 0 ≤ h2 ∧ 0 ≤ h3 ∧
      4 + (h0 + 2 * h1 + 2 * h2 + h3) ^ 2 ≤ 144 * s ^ 2 ∧
      sqDist (0, h0) (d 1) ≤ s ^ 2 ∧ sqDist (x1, h1) (d 9) ≤ s ^ 2 ∧
      sqDist (x2, h2) (d 4) ≤ s ^ 2 ∧ sqDist (1, h3) (d 7) ≤ s ^ 2 := by
  obtain ⟨⟨B1, hB1a, hB1b⟩, ⟨B2, hB2a, hB2b⟩⟩ := trans_B s d hL
  obtain ⟨h0, hh0, hL0a, hL0b⟩ := left_top s d hL
  obtain ⟨h3, hh3, hL3a, hL3b⟩ := right_top s d hL
  obtain ⟨L1, hL1y, hL1a, hL1b, hL1c⟩ := mid_left s d hL o t m hx0 hx3 hy03 hm1 hm4 hm7 hd hq hprof
  obtain ⟨L2, hL2y, hL2a, hL2b, hL2c⟩ := mid_right s d hL o t m hx3 hx6 hy36 hm1 hm9 hm7 hd hq hprof
  have hA0 := hL.anc 0 (by norm_num); rw [anc0] at hA0
  have hA6 := hL.anc 6 (by norm_num); rw [anc6] at hA6
  refine ⟨L1.1, L2.1, h0, L1.2, L2.2, h3, hh0, hL1y, hL2y, hh3, ?_, hL0b, hL1c, hL2c, hL3b⟩
  exact twelve_edge s (d 0) (d 3) (d 6) L1 L2 B1 B2 h0 h3 hA0 hB1a hB1b hB2a hB2b hA6 hL0a hL1a hL1b
    hL2a hL2b hL3a

end P10Optimality
