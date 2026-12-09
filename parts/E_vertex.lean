/-!
# Stage E (geometry): the vertex lemma

For a nonempty bounded set `F` cut out by finitely many closed disks of radius `R` and finitely
many closed axis-parallel half-planes, a lexicographically maximal point (maximal first
coordinate, then maximal second coordinate) is one of:
* a corner (an active vertical and an active horizontal line);
* the upper intersection of an active vertical line with an active circle;
* the right intersection of an active horizontal line with an active circle;
* an intersection point of two distinct active circles;
* the rightmost point `(w.1 + R, w.2)` of a disk.
No differentiability or general-position assumption is used: every non-vertex case is refuted by
an explicit feasible direction that increases the point lexicographically.
-/

namespace P10Optimality

open Filter Topology

/-- Finite constraint system: closed disks of common squared radius around `ctr`, and
half-planes `x ≤ a` (`a ∈ xu`), `a ≤ x` (`a ∈ xl`), `y ≤ b` (`b ∈ yu`), `b ≤ y` (`b ∈ yl`). -/
structure LCons where
  ctr : List Point
  xu : List ℝ
  xl : List ℝ
  yu : List ℝ
  yl : List ℝ

def LCons.feas (K : LCons) (r2 : ℝ) (p : Point) : Prop :=
  (∀ w ∈ K.ctr, sqDist p w ≤ r2) ∧ (∀ a ∈ K.xu, p.1 ≤ a) ∧ (∀ a ∈ K.xl, a ≤ p.1) ∧
    (∀ b ∈ K.yu, p.2 ≤ b) ∧ (∀ b ∈ K.yl, b ≤ p.2)

/-- `∀ b ∈ L` commutes with `∀ᶠ`. -/
theorem eventually_forall_list {α β : Type*} {l : Filter α} (L : List β) (P : β → α → Prop)
    (h : ∀ b ∈ L, ∀ᶠ x in l, P b x) : ∀ᶠ x in l, ∀ b ∈ L, P b x := by
  induction L with
  | nil => exact Filter.Eventually.of_forall (fun _ b hb => absurd hb (List.not_mem_nil))
  | cons a L ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    filter_upwards [h1, h2] with x hx1 hx2
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hx1
    · exact hx2 b hb

/-- the moved point `z + t v` -/
def mv (z v : Point) (t : ℝ) : Point := (z.1 + t * v.1, z.2 + t * v.2)

theorem sqDist_mv (z v w : Point) (t : ℝ) :
    sqDist (mv z v t) w = sqDist z w + t * (2 * ((z.1 - w.1) * v.1 + (z.2 - w.2) * v.2) +
      t * (v.1 ^ 2 + v.2 ^ 2)) := by
  unfold sqDist mv; ring

theorem continuous_sqDist_mv (z v w : Point) : Continuous fun t : ℝ => sqDist (mv z v t) w := by
  unfold sqDist mv; fun_prop

/-- Admissibility of a direction `v` at a feasible point `z`, constraint by constraint. -/
theorem move_feasible (K : LCons) (r2 : ℝ) (z v : Point) (hz : K.feas r2 z)
    (hc : ∀ w ∈ K.ctr, sqDist z w < r2 ∨ (z.1 - w.1) * v.1 + (z.2 - w.2) * v.2 < 0 ∨
      sqDist (z.1 + v.1, z.2 + v.2) w ≤ r2)
    (hxu : ∀ a ∈ K.xu, z.1 < a ∨ v.1 ≤ 0) (hxl : ∀ a ∈ K.xl, a < z.1 ∨ 0 ≤ v.1)
    (hyu : ∀ b ∈ K.yu, z.2 < b ∨ v.2 ≤ 0) (hyl : ∀ b ∈ K.yl, b < z.2 ∨ 0 ≤ v.2) :
    ∃ t > 0, K.feas r2 (mv z v t) := by
  obtain ⟨hzc, hzxu, hzxl, hzyu, hzyl⟩ := hz
  -- work in the filter `𝓝[>] 0`
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hlt1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  -- circles
  have hC : ∀ w ∈ K.ctr, ∀ᶠ t in 𝓝[>] (0 : ℝ), sqDist (mv z v t) w ≤ r2 := by
    intro w hw
    rcases hc w hw with h | h | h
    · have hcont := (continuous_sqDist_mv z v w).continuousAt (x := 0)
      have : sqDist (mv z v 0) w < r2 := by simpa [mv] using h
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), sqDist (mv z v t) w < r2 :=
        hcont.eventually_lt continuousAt_const this
      exact (hev.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.le
    · have hg : Continuous fun t : ℝ => 2 * ((z.1 - w.1) * v.1 + (z.2 - w.2) * v.2) +
          t * (v.1 ^ 2 + v.2 ^ 2) := by fun_prop
      have h0 : 2 * ((z.1 - w.1) * v.1 + (z.2 - w.2) * v.2) + 0 * (v.1 ^ 2 + v.2 ^ 2) < 0 := by
        linarith
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * ((z.1 - w.1) * v.1 + (z.2 - w.2) * v.2) +
          t * (v.1 ^ 2 + v.2 ^ 2) < 0 :=
        hg.continuousAt.eventually_lt continuousAt_const h0
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds, hpos] with t ht htp
      rw [sqDist_mv]
      have := hzc w hw
      nlinarith
    · filter_upwards [hpos, hlt1] with t ht0 ht1
      have hconv := sqDist_convex z (z.1 + v.1, z.2 + v.2) w t r2 ht0.le ht1.le (hzc w hw) h
      have e : mv z v t = ((1 - t) * z.1 + t * (z.1 + v.1), (1 - t) * z.2 + t * (z.2 + v.2)) := by
        unfold mv; ext <;> simp <;> ring
      rw [e]; exact hconv
  have hXU : ∀ a ∈ K.xu, ∀ᶠ t in 𝓝[>] (0 : ℝ), (mv z v t).1 ≤ a := by
    intro a ha
    rcases hxu a ha with h | h
    · have hcont : Continuous fun t : ℝ => (mv z v t).1 := by unfold mv; fun_prop
      have hev := hcont.continuousAt (x := 0) |>.eventually_lt continuousAt_const
        (show (mv z v 0).1 < a by simpa [mv] using h)
      exact (hev.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.le
    · filter_upwards [hpos] with t ht
      simp only [mv]; nlinarith [hzxu a ha]
  have hXL : ∀ a ∈ K.xl, ∀ᶠ t in 𝓝[>] (0 : ℝ), a ≤ (mv z v t).1 := by
    intro a ha
    rcases hxl a ha with h | h
    · have hcont : Continuous fun t : ℝ => (mv z v t).1 := by unfold mv; fun_prop
      have hev := (continuousAt_const (x := (0:ℝ)) (y := a)).eventually_lt
        (hcont.continuousAt (x := 0)) (show a < (mv z v 0).1 by simpa [mv] using h)
      exact (hev.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.le
    · filter_upwards [hpos] with t ht
      simp only [mv]; nlinarith [hzxl a ha]
  have hYU : ∀ b ∈ K.yu, ∀ᶠ t in 𝓝[>] (0 : ℝ), (mv z v t).2 ≤ b := by
    intro b hb
    rcases hyu b hb with h | h
    · have hcont : Continuous fun t : ℝ => (mv z v t).2 := by unfold mv; fun_prop
      have hev := hcont.continuousAt (x := 0) |>.eventually_lt continuousAt_const
        (show (mv z v 0).2 < b by simpa [mv] using h)
      exact (hev.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.le
    · filter_upwards [hpos] with t ht
      simp only [mv]; nlinarith [hzyu b hb]
  have hYL : ∀ b ∈ K.yl, ∀ᶠ t in 𝓝[>] (0 : ℝ), b ≤ (mv z v t).2 := by
    intro b hb
    rcases hyl b hb with h | h
    · have hcont : Continuous fun t : ℝ => (mv z v t).2 := by unfold mv; fun_prop
      have hev := (continuousAt_const (x := (0:ℝ)) (y := b)).eventually_lt
        (hcont.continuousAt (x := 0)) (show b < (mv z v 0).2 by simpa [mv] using h)
      exact (hev.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.le
    · filter_upwards [hpos] with t ht
      simp only [mv]; nlinarith [hzyl b hb]
  have hall := (eventually_forall_list _ _ hC).and ((eventually_forall_list _ _ hXU).and
    ((eventually_forall_list _ _ hXL).and ((eventually_forall_list _ _ hYU).and
      ((eventually_forall_list _ _ hYL).and hpos))))
  obtain ⟨t, h1, h2, h3, h4, h5, h6⟩ := hall.exists
  exact ⟨t, h6, h1, h2, h3, h4, h5⟩

/-- The feasible set is closed. -/
theorem isClosed_feas (K : LCons) (r2 : ℝ) : IsClosed {p : Point | K.feas r2 p} := by
  have e : {p : Point | K.feas r2 p} =
      (⋂ w ∈ K.ctr, {p : Point | sqDist p w ≤ r2}) ∩ (⋂ a ∈ K.xu, {p : Point | p.1 ≤ a}) ∩
      (⋂ a ∈ K.xl, {p : Point | a ≤ p.1}) ∩ (⋂ b ∈ K.yu, {p : Point | p.2 ≤ b}) ∩
      (⋂ b ∈ K.yl, {p : Point | b ≤ p.2}) := by
    ext p; simp [LCons.feas, and_assoc]
  rw [e]
  refine ((((isClosed_iInter fun w => isClosed_iInter fun _ => ?_).inter
    (isClosed_iInter fun a => isClosed_iInter fun _ => ?_)).inter
    (isClosed_iInter fun a => isClosed_iInter fun _ => ?_)).inter
    (isClosed_iInter fun b => isClosed_iInter fun _ => ?_)).inter
    (isClosed_iInter fun b => isClosed_iInter fun _ => ?_)
  · exact isClosed_le (by unfold sqDist; fun_prop) continuous_const
  · exact isClosed_le continuous_fst continuous_const
  · exact isClosed_le continuous_const continuous_fst
  · exact isClosed_le continuous_snd continuous_const
  · exact isClosed_le continuous_const continuous_snd

/-- Existence of a lexicographic maximum on a nonempty bounded feasible set. -/
theorem exists_lexmax (K : LCons) (r2 : ℝ) (z0 : Point) (h0 : K.feas r2 z0) (B : ℝ)
    (hB : ∀ p, K.feas r2 p → |p.1| ≤ B ∧ |p.2| ≤ B) :
    ∃ z, K.feas r2 z ∧ ∀ p, K.feas r2 p → p.1 < z.1 ∨ (p.1 = z.1 ∧ p.2 ≤ z.2) := by
  set F := {p : Point | K.feas r2 p} with hF
  have hbox : F ⊆ Set.Icc (-B) B ×ˢ Set.Icc (-B) B := by
    intro p hp
    obtain ⟨h1, h2⟩ := hB p hp
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hcomp : IsCompact F :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_feas K r2) hbox
  obtain ⟨z1, hz1, hmax1⟩ := hcomp.exists_isMaxOn ⟨z0, h0⟩ continuous_fst.continuousOn
  set F1 := F ∩ {p : Point | p.1 = z1.1} with hF1
  have hcomp1 : IsCompact F1 := hcomp.inter_right (isClosed_eq continuous_fst continuous_const)
  obtain ⟨z, hz, hmax⟩ := hcomp1.exists_isMaxOn ⟨z1, hz1, rfl⟩ continuous_snd.continuousOn
  refine ⟨z, hz.1, fun p hp => ?_⟩
  have hp1 : p.1 ≤ z1.1 := hmax1 hp
  have hz1' : z.1 = z1.1 := hz.2
  rcases lt_or_eq_of_le hp1 with h | h
  · left; rw [hz1']; exact h
  · right
    refine ⟨by rw [hz1', h], ?_⟩
    exact hmax ⟨hp, h⟩

/-- **Vertex lemma.** -/
theorem vertex (K : LCons) (R : ℝ) (hR : 0 < R) (z0 : Point) (h0 : K.feas (R ^ 2) z0) (B : ℝ)
    (hB : ∀ p, K.feas (R ^ 2) p → |p.1| ≤ B ∧ |p.2| ≤ B) :
    ∃ z, K.feas (R ^ 2) z ∧
      (((z.1 ∈ K.xu ∨ z.1 ∈ K.xl) ∧ (z.2 ∈ K.yu ∨ z.2 ∈ K.yl)) ∨
       ((z.1 ∈ K.xu ∨ z.1 ∈ K.xl) ∧ ∃ w ∈ K.ctr, sqDist z w = R ^ 2 ∧ w.2 ≤ z.2) ∨
       ((z.2 ∈ K.yu ∨ z.2 ∈ K.yl) ∧ ∃ w ∈ K.ctr, sqDist z w = R ^ 2 ∧ w.1 ≤ z.1) ∨
       (∃ u ∈ K.ctr, ∃ v ∈ K.ctr, u ≠ v ∧ sqDist z u = R ^ 2 ∧ sqDist z v = R ^ 2) ∨
       (∃ w ∈ K.ctr, z = (w.1 + R, w.2))) := by
  obtain ⟨z, hz, hlex⟩ := exists_lexmax K (R ^ 2) z0 h0 B hB
  refine ⟨z, hz, ?_⟩
  obtain ⟨hzc, hzxu, hzxl, hzyu, hzyl⟩ := hz
  -- a feasible move contradicting lexicographic maximality
  have nomove : ∀ v : Point, (0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2)) →
      (∀ w ∈ K.ctr, sqDist z w < R ^ 2 ∨ (z.1 - w.1) * v.1 + (z.2 - w.2) * v.2 < 0 ∨
        sqDist (z.1 + v.1, z.2 + v.2) w ≤ R ^ 2) →
      (∀ a ∈ K.xu, z.1 < a ∨ v.1 ≤ 0) → (∀ a ∈ K.xl, a < z.1 ∨ 0 ≤ v.1) →
      (∀ b ∈ K.yu, z.2 < b ∨ v.2 ≤ 0) → (∀ b ∈ K.yl, b < z.2 ∨ 0 ≤ v.2) → False := by
    intro v hv hc hxu hxl hyu hyl
    obtain ⟨t, ht, hft⟩ := move_feasible K (R ^ 2) z v ⟨hzc, hzxu, hzxl, hzyu, hzyl⟩ hc hxu hxl hyu hyl
    rcases hlex _ hft with h | ⟨h1, h2⟩
    · simp only [mv] at h
      rcases hv with hv | ⟨hv0, _⟩
      · nlinarith
      · rw [hv0] at h; simp at h
    · simp only [mv] at h1 h2
      rcases hv with hv | ⟨hv0, hv1⟩
      · have : t * v.1 = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> linarith
      · nlinarith
  -- activity
  by_cases hX : z.1 ∈ K.xu ∨ z.1 ∈ K.xl
  · by_cases hY : z.2 ∈ K.yu ∨ z.2 ∈ K.yl
    · exact Or.inl ⟨hX, hY⟩
    · by_cases hW : ∃ w ∈ K.ctr, sqDist z w = R ^ 2 ∧ w.2 ≤ z.2
      · exact Or.inr (Or.inl ⟨hX, hW⟩)
      · exfalso
        push Not at hY hW
        refine nomove (0, 1) (Or.inr ⟨rfl, one_pos⟩) ?_ ?_ ?_ ?_ ?_
        · intro w hw
          rcases lt_or_eq_of_le (hzc w hw) with h | h
          · exact Or.inl h
          · right; left
            have := hW w hw h
            simp; linarith
        · intro a _; right; simp
        · intro a _; right; simp
        · intro b hb; left
          exact lt_of_le_of_ne (hzyu b hb) (fun h => hY.1 (h ▸ hb))
        · intro b hb; right; simp
  · push Not at hX
    by_cases hY : z.2 ∈ K.yu ∨ z.2 ∈ K.yl
    · by_cases hW : ∃ w ∈ K.ctr, sqDist z w = R ^ 2 ∧ w.1 ≤ z.1
      · exact Or.inr (Or.inr (Or.inl ⟨hY, hW⟩))
      · exfalso
        push Not at hW
        refine nomove (1, 0) (Or.inl one_pos) ?_ ?_ ?_ ?_ ?_
        · intro w hw
          rcases lt_or_eq_of_le (hzc w hw) with h | h
          · exact Or.inl h
          · right; left
            have := hW w hw h
            simp; linarith
        · intro a ha; left
          exact lt_of_le_of_ne (hzxu a ha) (fun h => hX.1 (h ▸ ha))
        · intro a _; right; simp
        · intro b _; right; simp
        · intro b _; right; simp
    · push Not at hY
      by_cases h2 : ∃ u ∈ K.ctr, ∃ v ∈ K.ctr, u ≠ v ∧ sqDist z u = R ^ 2 ∧ sqDist z v = R ^ 2
      · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
      · by_cases h1 : ∃ w ∈ K.ctr, sqDist z w = R ^ 2
        · obtain ⟨w, hw, hwa⟩ := h1
          -- unique active circle
          have huniq : ∀ u ∈ K.ctr, sqDist z u = R ^ 2 → u = w := by
            intro u hu hua
            by_contra hne
            exact h2 ⟨u, hu, w, hw, hne, hua, hwa⟩
          by_cases hext : z = (w.1 + R, w.2)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, hw, hext⟩)))
          · exfalso
            -- move toward the rightmost point of the active disk
            have hzx : z.1 - w.1 < R := by
              have hsq : (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 = R ^ 2 := by simpa [sqDist] using hwa
              by_contra hge
              push Not at hge
              have h22 : (z.2 - w.2) ^ 2 ≤ 0 := by nlinarith
              have hy : z.2 = w.2 := by nlinarith [sq_nonneg (z.2 - w.2)]
              have hx : z.1 - w.1 = R := by nlinarith
              exact hext (Prod.ext (by simp; linarith) (by simp; exact hy))
            refine nomove (w.1 + R - z.1, w.2 - z.2) (Or.inl (by simp; linarith)) ?_ ?_ ?_ ?_ ?_
            · intro u hu
              rcases lt_or_eq_of_le (hzc u hu) with h | h
              · exact Or.inl h
              · right; right
                rw [huniq u hu h]
                simp only [sqDist]
                ring_nf
                nlinarith
            · intro a ha; left
              exact lt_of_le_of_ne (hzxu a ha) (fun h => hX.1 (h ▸ ha))
            · intro a ha; left
              exact lt_of_le_of_ne (hzxl a ha) (fun h => hX.2 (h ▸ ha))
            · intro b hb; left
              exact lt_of_le_of_ne (hzyu b hb) (fun h => hY.1 (h ▸ hb))
            · intro b hb; left
              exact lt_of_le_of_ne (hzyl b hb) (fun h => hY.2 (h.symm ▸ hb))
        · exfalso
          push Not at h1
          refine nomove (1, 0) (Or.inl one_pos) ?_ ?_ ?_ ?_ ?_
          · intro w hw
            exact Or.inl (lt_of_le_of_ne (hzc w hw) (h1 w hw))
          · intro a ha; left
            exact lt_of_le_of_ne (hzxu a ha) (fun h => hX.1 (h ▸ ha))
          · intro a _; right; simp
          · intro b _; right; simp
          · intro b _; right; simp

end P10Optimality
