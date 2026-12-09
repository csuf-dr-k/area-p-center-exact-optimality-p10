/-!
# Stage F (soundness, part 5): generation completeness inside a cell

The candidates enumerated for a cell contain every rounded vertex candidate lying in the cell:
the generating witnesses pass the annulus filter, circle pairs pass the bisector pre-filter, and
the verified square roots coincide with the exact integer square roots `Nat.sqrt`.
-/

namespace P10Cert

open P10Optimality

theorem isIsq_iff (k n : ℕ) : isIsq k n = true ↔ k = Nat.sqrt n := by
  rw [Nat.eq_sqrt]
  unfold isIsq sq
  simp only [Bool.and_eq_true, nble, nblt, nmul, decide_eq_true_eq, Nat.succ_eq_add_one]

theorem noSentinel_spec (l : List (ℕ × ℕ)) (h : noSentinel l = true) : ∀ p ∈ l, p.1 ≠ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [noSentinel, Bool.and_eq_true, Bool.not_eq_true', nbeq, decide_eq_false_iff_not] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

/-- with no sentinel, the circle-circle candidates use the exact integer square root -/
theorem ccCands_exact (s t : ℕ × ℕ) (hnos : ∀ p ∈ ccCands s t, p.1 ≠ 0)
    (hL1 : d2 s.1 s.2 t.1 t.2 ≤ FR2) (hL2 : 0 < d2 s.1 s.2 t.1 t.2) :
    ccCands s t = ccPair s t (Nat.sqrt (ccN (d2 s.1 s.2 t.1 t.2))) := by
  rw [ccCands_eq] at hnos ⊢
  obtain ⟨hv, he⟩ := ccCandsK_spec s t _ _ hnos hL1 hL2
  rw [he, (isIsq_iff _ _).mp hv]

theorem vlCand_exact (a : ℕ) (w : ℕ × ℕ) (hnos : ∀ p ∈ vlCand a w, p.1 ≠ 0)
    (he : sq (adiff a w.1) ≤ R2) :
    vlCand a w = [(a, Nat.add w.2 (Nat.sqrt (Nat.sub R2 (sq (adiff a w.1)))))] := by
  rw [vlCand_eq] at hnos ⊢
  generalize isq (Nat.sub R2 (sq (adiff a w.1))) = t at hnos ⊢
  unfold vlCandK at hnos ⊢
  have hc : Nat.ble (sq (adiff a w.1)) R2 = true := by rw [nble, decide_eq_true_iff]; exact he
  rw [hc, Bool.cond_true] at hnos ⊢
  by_cases hv : isIsq t (Nat.sub R2 (sq (adiff a w.1))) = true
  · rw [hv, Bool.cond_true, (isIsq_iff _ _).mp hv]
  · rw [Bool.not_eq_true] at hv
    rw [hv] at hnos
    exact absurd rfl (hnos (0, 0) (List.mem_singleton_self _))

theorem hlCand_exact (b : ℕ) (w : ℕ × ℕ) (hnos : ∀ p ∈ hlCand b w, p.1 ≠ 0)
    (he : sq (adiff b w.2) ≤ R2) :
    hlCand b w = [(Nat.add w.1 (Nat.sqrt (Nat.sub R2 (sq (adiff b w.2)))), b)] := by
  rw [hlCand_eq] at hnos ⊢
  generalize isq (Nat.sub R2 (sq (adiff b w.2))) = t at hnos ⊢
  unfold hlCandK at hnos ⊢
  have hc : Nat.ble (sq (adiff b w.2)) R2 = true := by rw [nble, decide_eq_true_iff]; exact he
  rw [hc, Bool.cond_true] at hnos ⊢
  by_cases hv : isIsq t (Nat.sub R2 (sq (adiff b w.2))) = true
  · rw [hv, Bool.cond_true, (isIsq_iff _ _).mp hv]
  · rw [Bool.not_eq_true] at hv
    rw [hv] at hnos
    exact absurd rfl (hnos (0, 0) (List.mem_singleton_self _))

/-! ## Membership in the cell enumeration -/

theorem mem_cellCands_corner (cx2 cy2 r : ℕ) (A : List (ℕ × ℕ)) (XS YS : List ℕ) (a b : ℕ)
    (ha : a ∈ XS) (hb : b ∈ YS) : (a, b) ∈ cellCands cx2 cy2 r A XS YS := by
  unfold cellCands
  simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  left; left; left; left
  exact ⟨a, ha, b, hb, rfl⟩

theorem mem_cellCands_vl (cx2 cy2 r : ℕ) (A : List (ℕ × ℕ)) (XS YS : List ℕ) (a : ℕ) (w : ℕ × ℕ)
    (ha : a ∈ XS) (hw : w ∈ A) (c : ℕ × ℕ) (hc : c ∈ vlCand a w) : c ∈ cellCands cx2 cy2 r A XS YS := by
  unfold cellCands
  simp only [List.mem_append, List.mem_flatMap]
  left; left; left; right
  exact ⟨a, ha, w, hw, hc⟩

theorem mem_cellCands_hl (cx2 cy2 r : ℕ) (A : List (ℕ × ℕ)) (XS YS : List ℕ) (b : ℕ) (w : ℕ × ℕ)
    (hb : b ∈ YS) (hw : w ∈ A) (c : ℕ × ℕ) (hc : c ∈ hlCand b w) : c ∈ cellCands cx2 cy2 r A XS YS := by
  unfold cellCands
  simp only [List.mem_append, List.mem_flatMap]
  left; left; right
  exact ⟨b, hb, w, hw, hc⟩

theorem mem_cellCands_ext (cx2 cy2 r : ℕ) (A : List (ℕ × ℕ)) (XS YS : List ℕ) (w : ℕ × ℕ)
    (hw : w ∈ A) : (Nat.add w.1 RR, w.2) ∈ cellCands cx2 cy2 r A XS YS := by
  unfold cellCands
  simp only [List.mem_append, List.mem_map]
  left; right
  exact ⟨w, hw, rfl⟩

theorem pairCands_sub (cx2 cy2 r : ℕ) :
    ∀ (A : List (ℕ × ℕ)) (s t : ℕ × ℕ), [s, t].Sublist A → bisOK cx2 cy2 r s t = true →
      ∀ c ∈ ccCands s t, c ∈ pairCands cx2 cy2 r A := by
  intro A
  induction A with
  | nil => intro s t h; simp at h
  | cons a A ih =>
    intro s t hsub hb c hc
    simp only [pairCands, List.mem_append, List.mem_flatMap]
    rcases List.sublist_cons_iff.mp hsub with h | ⟨r, hr, hrsub⟩
    · right; exact ih s t h hb c hc
    · simp only [List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      left
      refine ⟨t, List.singleton_sublist.mp hrsub, ?_⟩
      rw [hb, Bool.cond_true]; exact hc

theorem sublist_pair_of_mem (W : List (ℕ × ℕ)) (u v : ℕ × ℕ) (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v) :
    [u, v].Sublist W ∨ [v, u].Sublist W := by
  induction W with
  | nil => simp at hu
  | cons a W ih =>
    rcases List.mem_cons.mp hu with rfl | hu'
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact absurd rfl hne
      · left; exact List.Sublist.cons_cons _ (List.singleton_sublist.mpr hv')
    · rcases List.mem_cons.mp hv with rfl | hv'
      · right; exact List.Sublist.cons_cons _ (List.singleton_sublist.mpr hu')
      · rcases ih hu' hv' with h | h
        · left; exact List.Sublist.cons _ h
        · right; exact List.Sublist.cons _ h

theorem sublist_filter_pair (W : List (ℕ × ℕ)) (p : ℕ × ℕ → Bool) (s t : ℕ × ℕ) (h : [s, t].Sublist W)
    (hs : p s = true) (ht : p t = true) : [s, t].Sublist (W.filter p) := by
  have := h.filter p
  simpa [List.filter, hs, ht] using this

/-! ## Annulus and bisector admissibility -/

theorem adiff_comm (a b : ℕ) : adiff a b = adiff b a := by
  unfold adiff; simp only [nadd, nsub]; omega

theorem gapN_le (a b0 b1 X : ℕ) (h0 : b0 ≤ X) (h1 : X ≤ b1) : gapN a b0 b1 ≤ adiff X a := by
  unfold gapN adiff; simp only [nadd, nsub]; omega

theorem adiff_le_nmax (a b0 b1 X : ℕ) (h0 : b0 ≤ X) (h1 : X ≤ b1) :
    adiff X a ≤ nmax (adiff a b0) (adiff a b1) := by
  rw [nmax_eq]; unfold adiff; simp only [nadd, nsub]; omega

theorem sq_mono (a b : ℕ) (h : a ≤ b) : sq a ≤ sq b := by
  unfold sq; simp only [nmul]; exact Nat.mul_le_mul h h

theorem d2_eq (x y u v : ℕ) : d2 x y u v = sq (adiff x u) + sq (adiff y v) := by
  unfold d2; simp only [nadd]

theorem annulus_of (q : Cell) (w : ℕ × ℕ) (X Y : ℕ) (hx0 : q.x0 ≤ X) (hx1 : X ≤ q.x1)
    (hy0 : q.y0 ≤ Y) (hy1 : Y ≤ q.y1) (hlo : RLO2 ≤ d2 X Y w.1 w.2) (hhi : d2 X Y w.1 w.2 ≤ RHO2) :
    annulus q w = true := by
  unfold annulus
  rw [Bool.and_eq_true, nble, nble, decide_eq_true_iff, decide_eq_true_iff, nadd, nadd]
  rw [d2_eq] at hlo hhi
  constructor
  · exact le_trans (Nat.add_le_add (sq_mono _ _ (gapN_le _ _ _ _ hx0 hx1))
      (sq_mono _ _ (gapN_le _ _ _ _ hy0 hy1))) hhi
  · exact le_trans hlo (Nat.add_le_add (sq_mono _ _ (adiff_le_nmax _ _ _ _ hx0 hx1))
      (sq_mono _ _ (adiff_le_nmax _ _ _ _ hy0 hy1)))

/-- **Lower slack.**  A point within 2 per coordinate of a point at distance exactly `R ≥ 27`
from `w` is at distance at least `R - 3` from `w`. -/
theorem far_slack (c z w : Point) (R : ℝ) (hR : 27 ≤ R) (h1 : |c.1 - z.1| < 2) (h2 : |c.2 - z.2| < 2)
    (hz : sqDist z w = R ^ 2) : (R - 3) ^ 2 ≤ sqDist c w := by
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
  have hcs : (e1 * f1 + e2 * f2) ^ 2 ≤ (e1 ^ 2 + e2 ^ 2) * (f1 ^ 2 + f2 ^ 2) := by
    nlinarith [sq_nonneg (e1 * f2 - e2 * f1)]
  have hdot : -(3 * R - 9 / 2) ≤ e1 * f1 + e2 * f2 := by
    by_contra h; push Not at h
    have h3 : (3 * R - 9 / 2) ^ 2 < (e1 * f1 + e2 * f2) ^ 2 := by nlinarith
    have h4 : (e1 ^ 2 + e2 ^ 2) * (f1 ^ 2 + f2 ^ 2) ≤ 8 * R ^ 2 := by
      rw [hz]; nlinarith [sq_nonneg R]
    nlinarith
  nlinarith [sq_nonneg e1, sq_nonneg e2]

/-- signed dot product of the bisector test, as an integer -/
theorem bisOK_spec (cx2 cy2 r : ℕ) (s t : ℕ × ℕ)
    (h : (((cx2 : ℝ) - s.1 - t.1) * ((t.1 : ℝ) - s.1) + ((cy2 : ℝ) - s.2 - t.2) * ((t.2 : ℝ) - s.2)) ^ 2
        ≤ (r : ℝ) * (((t.1 : ℝ) - s.1) ^ 2 + ((t.2 : ℝ) - s.2) ^ 2)) :
    bisOK cx2 cy2 r s t = true := by
  unfold bisOK
  simp only [nsub, nadd, nmul, nble, decide_eq_true_iff]
  rw [d2_eq]
  have key : ((sq (adiff ((cx2 - (s.1 + t.1)) * (t.1 - s.1) + (s.1 + t.1 - cx2) * (s.1 - t.1) +
      ((cy2 - (s.2 + t.2)) * (t.2 - s.2) + (s.2 + t.2 - cy2) * (s.2 - t.2)))
      ((cx2 - (s.1 + t.1)) * (s.1 - t.1) + (s.1 + t.1 - cx2) * (t.1 - s.1) +
      ((cy2 - (s.2 + t.2)) * (s.2 - t.2) + (s.2 + t.2 - cy2) * (t.2 - s.2)))) : ℕ) : ℝ) =
      (((cx2 : ℝ) - s.1 - t.1) * ((t.1 : ℝ) - s.1) + ((cy2 : ℝ) - s.2 - t.2) * ((t.2 : ℝ) - s.2)) ^ 2 := by
    rw [sq_adiff_real]
    congr 1
    push_cast
    have e1 : ((cx2 - (s.1 + t.1) : ℕ) : ℝ) - ((s.1 + t.1 - cx2 : ℕ) : ℝ) = (cx2 : ℝ) - s.1 - t.1 := by
      rcases le_total cx2 (s.1 + t.1) with hh | hh
      · rw [Nat.sub_eq_zero_of_le hh, Nat.cast_sub hh]; push_cast; ring
      · rw [Nat.sub_eq_zero_of_le hh, Nat.cast_sub hh]; push_cast; ring
    have e2 : ((cy2 - (s.2 + t.2) : ℕ) : ℝ) - ((s.2 + t.2 - cy2 : ℕ) : ℝ) = (cy2 : ℝ) - s.2 - t.2 := by
      rcases le_total cy2 (s.2 + t.2) with hh | hh
      · rw [Nat.sub_eq_zero_of_le hh, Nat.cast_sub hh]; push_cast; ring
      · rw [Nat.sub_eq_zero_of_le hh, Nat.cast_sub hh]; push_cast; ring
    have e3 : ((t.1 - s.1 : ℕ) : ℝ) - ((s.1 - t.1 : ℕ) : ℝ) = (t.1 : ℝ) - s.1 := by
      rcases le_total t.1 s.1 with hh | hh
      · rw [Nat.sub_eq_zero_of_le hh, Nat.cast_sub hh]; push_cast; ring
      · rw [Nat.sub_eq_zero_of_le hh, Nat.cast_sub hh]; push_cast; ring
    have e4 : ((t.2 - s.2 : ℕ) : ℝ) - ((s.2 - t.2 : ℕ) : ℝ) = (t.2 : ℝ) - s.2 := by
      rcases le_total t.2 s.2 with hh | hh
      · rw [Nat.sub_eq_zero_of_le hh, Nat.cast_sub hh]; push_cast; ring
      · rw [Nat.sub_eq_zero_of_le hh, Nat.cast_sub hh]; push_cast; ring
    rw [← e1, ← e2, ← e3, ← e4]; ring
  have hL : ((sq (adiff s.1 t.1) + sq (adiff s.2 t.2) : ℕ) : ℝ) =
      ((t.1 : ℝ) - s.1) ^ 2 + ((t.2 : ℝ) - s.2) ^ 2 := by
    push_cast; rw [sq_adiff_real, sq_adiff_real]; ring
  have : ((sq (adiff ((cx2 - (s.1 + t.1)) * (t.1 - s.1) + (s.1 + t.1 - cx2) * (s.1 - t.1) +
      ((cy2 - (s.2 + t.2)) * (t.2 - s.2) + (s.2 + t.2 - cy2) * (s.2 - t.2)))
      ((cx2 - (s.1 + t.1)) * (s.1 - t.1) + (s.1 + t.1 - cx2) * (t.1 - s.1) +
      ((cy2 - (s.2 + t.2)) * (s.2 - t.2) + (s.2 + t.2 - cy2) * (t.2 - s.2)))) : ℕ) : ℝ) ≤
      ((r * (sq (adiff s.1 t.1) + sq (adiff s.2 t.2)) : ℕ) : ℝ) := by
    rw [key]; push_cast; rw [sq_adiff_real, sq_adiff_real]; nlinarith [h]
  exact_mod_cast this

end P10Cert
