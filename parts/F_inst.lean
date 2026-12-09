/-!
# Stage F (soundness, part 6): instance-level exclusion theorem

Real semantics in offset scaled coordinates (`X = 10^6 x + 2^19`).  For a certificate instance
whose cell checks and refutation check evaluate to `true`, no ten real centers satisfy the group
regions, cover all witnesses at radius `RR`, and violate every layout box.
-/

namespace P10Cert

open P10Optimality

def RRr : ℝ := ((RR : ℕ) : ℝ)

def wpt (I : Inst) (j : ℕ) : Point := pt (I.W.getD j (0, 0))
def apt (g : ℕ) : Point := pt (ancX g, ancY g)
def bxOf (I : Inst) (k g : ℕ) : ℕ × ℕ × ℕ × ℕ := (I.lay.getD k []).getD g (0, 0, 0, 0)

/-- strict violation of a layout box through one of its active bounds -/
def Viol (bx : ℕ × ℕ × ℕ × ℕ) (Z : Point) : Prop :=
  (bx.1 ≠ 0 ∧ Z.1 < bx.1) ∨ (bx.2.1 ≠ 0 ∧ (bx.2.1 : ℝ) < Z.1) ∨
  (bx.2.2.1 ≠ 0 ∧ Z.2 < bx.2.2.1) ∨ (bx.2.2.2 ≠ 0 ∧ (bx.2.2.2 : ℝ) < Z.2)

def inQr (Z : Point) : Prop :=
  ((OFF : ℕ) : ℝ) ≤ Z.1 ∧ Z.1 ≤ ((OFF + DD : ℕ) : ℝ) ∧ ((OFF : ℕ) : ℝ) ≤ Z.2 ∧ Z.2 ≤ ((OFF + DD : ℕ) : ℝ)

/-- admissible region of the center of group `g` -/
def GroupReg (I : Inst) (g : ℕ) (Z : Point) : Prop :=
  if g < 9 then sqDist Z (apt g) ≤ RRr ^ 2 ∧ (I.inQ = true → inQr Z)
  else (I.ex0 : ℝ) ≤ Z.1 ∧ Z.1 ≤ I.ex1 ∧ (I.ey0 : ℝ) ≤ Z.2 ∧ Z.2 ≤ I.ey1

/-- checkable data conditions of an instance -/
structure InstOK (I : Inst) (n nch : ℕ) (tabs : List MT) : Prop where
  hn : I.W.length = n
  hnch : n ≤ 47 * nch
  htabs : tabs.length = 10
  hW : ∀ w ∈ I.W, OFF ≤ w.1 ∧ w.1 ≤ OFF + DD ∧ OFF ≤ w.2 ∧ w.2 ≤ OFF + DD
  hanc : ∀ g < 9, (ancX g, ancY g) ∈ I.W
  hEx : I.ex0 ∈ I.XS ∧ I.ex1 ∈ I.XS ∧ I.ey0 ∈ I.YS ∧ I.ey1 ∈ I.YS
  hEbox : OFF ≤ I.ex0 ∧ I.ex0 ≤ I.ex1 ∧ I.ex1 ≤ OFF + DD ∧ OFF ≤ I.ey0 ∧ I.ey0 ≤ I.ey1 ∧ I.ey1 ≤ OFF + DD
  hQ : I.inQ = true → OFF ∈ I.XS ∧ OFF + DD ∈ I.XS ∧ OFF ∈ I.YS ∧ OFF + DD ∈ I.YS
  hlay : ∀ k < I.lay.length, ∀ g < 10,
    ((bxOf I k g).1 ≠ 0 → (bxOf I k g).1 ∈ I.XS) ∧ ((bxOf I k g).2.1 ≠ 0 → (bxOf I k g).2.1 ∈ I.XS) ∧
    ((bxOf I k g).2.2.1 ≠ 0 → (bxOf I k g).2.2.1 ∈ I.YS) ∧
    ((bxOf I k g).2.2.2 ≠ 0 → (bxOf I k g).2.2.2 ∈ I.YS)

/-- Boolean check of the layout-line data condition -/
def layChk (I : Inst) : Bool :=
  (List.range I.lay.length).all fun k => (List.range 10).all fun g =>
    ((bxOf I k g).1 == 0 || I.XS.contains (bxOf I k g).1) &&
    ((bxOf I k g).2.1 == 0 || I.XS.contains (bxOf I k g).2.1) &&
    ((bxOf I k g).2.2.1 == 0 || I.YS.contains (bxOf I k g).2.2.1) &&
    ((bxOf I k g).2.2.2 == 0 || I.YS.contains (bxOf I k g).2.2.2)

theorem layChk_spec (I : Inst) (h : layChk I = true) : ∀ k < I.lay.length, ∀ g < 10,
    ((bxOf I k g).1 ≠ 0 → (bxOf I k g).1 ∈ I.XS) ∧ ((bxOf I k g).2.1 ≠ 0 → (bxOf I k g).2.1 ∈ I.XS) ∧
    ((bxOf I k g).2.2.1 ≠ 0 → (bxOf I k g).2.2.1 ∈ I.YS) ∧
    ((bxOf I k g).2.2.2 ≠ 0 → (bxOf I k g).2.2.2 ∈ I.YS) := by
  intro k hk g hg
  unfold layChk at h
  rw [List.all_eq_true] at h
  have h1 := h k (List.mem_range.mpr hk)
  rw [List.all_eq_true] at h1
  have h2 := h1 g (List.mem_range.mpr hg)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h2
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h2
  exact ⟨fun hne => a.resolve_left hne, fun hne => b.resolve_left hne,
    fun hne => c.resolve_left hne, fun hne => d.resolve_left hne⟩

def cellAt (lo st i j : ℕ) : Cell := ⟨lo + i * st, lo + (i + 1) * st, lo + j * st, lo + (j + 1) * st⟩

/-- grid region requirement -/
def GridOK (I : Inst) (lo st G : ℕ) : Prop :=
  0 < st ∧ (if I.inQ then lo + 2 ≤ OFF ∧ OFF + DD + 2 < lo + G * st
            else lo + RR + 3 ≤ OFF ∧ OFF + DD + RR + 3 < lo + G * st)

instance (I : Inst) (lo st G : ℕ) : Decidable (GridOK I lo st G) := by
  unfold GridOK; infer_instance

theorem cell_of_grid (lo st G X Y : ℕ) (hst : 0 < st) (hx0 : lo ≤ X) (hx1 : X < lo + G * st)
    (hy0 : lo ≤ Y) (hy1 : Y < lo + G * st) :
    ∃ i < G, ∃ j < G, inCell (cellAt lo st i j) X Y = true := by
  refine ⟨(X - lo) / st, ?_, (Y - lo) / st, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hst]; omega
  · rw [Nat.div_lt_iff_lt_mul hst]; omega
  · rw [inCell_spec]; unfold cellAt; simp only
    have h1 := Nat.div_mul_le_self (X - lo) st
    have h2 := Nat.lt_div_mul_add (a := X - lo) hst
    have h3 := Nat.div_mul_le_self (Y - lo) st
    have h4 := Nat.lt_div_mul_add (a := Y - lo) hst
    refine ⟨by omega, ?_, by omega, ?_⟩
    · rw [add_mul, one_mul]; omega
    · rw [add_mul, one_mul]; omega

theorem cellOK_facts (I : Inst) (n nch : ℕ) (tabs : List MT) (P : WPack) (q : Cell) (h : ℕ)
    (ents : List (ℕ × ℕ × List ℕ)) (hok : cellOK I n nch tabs P q h ents = true) :
    (q.x1 - q.x0) * (q.x1 - q.x0) + (q.y1 - q.y0) * (q.y1 - q.y0) ≤ h * h ∧
    ∀ p ∈ cellCands (Nat.add q.x0 q.x1) (Nat.add q.y0 q.y1) (sq (Nat.add h 6))
      (I.W.filter (annulus q)) (I.XS.filter (fun a => Nat.ble q.x0 a && Nat.blt a q.x1))
      (I.YS.filter (fun b => Nat.ble q.y0 b && Nat.blt b q.y1)), p.1 ≠ 0 := by
  unfold cellOK at hok
  simp only at hok
  rw [packL_eq] at hok
  simp only [Nat.mul_zero, pow_zero, mul_one, zero_add, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨_, _⟩, hh⟩, hns⟩, _⟩, _⟩ := hok
  refine ⟨?_, noSentinel_spec _ hns⟩
  unfold sq at hh; simp only [nble, nadd, nmul, nsub, decide_eq_true_eq] at hh
  exact hh

theorem lines_cast (l : List ℕ) (v : ℝ) (h : v ∈ l.map (fun a : ℕ => (a : ℝ))) : ∃ a ∈ l, v = a := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h; exact ⟨a, ha, rfl⟩

theorem pt_inj (a b : ℕ × ℕ) (h : pt a = pt b) : a = b := by
  unfold pt at h
  simp only [Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

theorem pt_fst (a : ℕ × ℕ) : (pt a).1 = a.1 := rfl
theorem pt_snd (a : ℕ × ℕ) : (pt a).2 = a.2 := rfl

/-- squared integer distance as a real squared distance -/
theorem d2_sqDist (X Y : ℕ) (w : ℕ × ℕ) : ((d2 X Y w.1 w.2 : ℕ) : ℝ) = sqDist (pt (X, Y)) (pt w) := by
  rw [d2_real]; rfl

theorem RHO2_real : ((RHO2 : ℕ) : ℝ) = (RRr + 3) ^ 2 := by
  unfold RHO2 RRr; rw [RR_real]; norm_num

theorem RLO2_real : ((RLO2 : ℕ) : ℝ) = (RRr - 3) ^ 2 := by
  unfold RLO2 RRr; rw [RR_real]; norm_num

/-- the annulus filter passes for a witness at distance exactly `R` from a point within 2 of `c` -/
theorem annulus_pass (q : Cell) (w : ℕ × ℕ) (c : ℕ × ℕ) (hc : inCell q c.1 c.2 = true) (z : Point)
    (h1 : |(c.1 : ℝ) - z.1| < 2) (h2 : |(c.2 : ℝ) - z.2| < 2) (hz : sqDist z (pt w) = RRr ^ 2) :
    annulus q w = true := by
  rw [inCell_spec] at hc
  have hR : RRr = 218240 := RR_real
  have hhi := near_slack (pt c) z (pt w) RRr (by rw [hR]; norm_num) h1 h2 hz.le
  have hlo := far_slack (pt c) z (pt w) RRr (by rw [hR]; norm_num) h1 h2 hz
  rw [← d2_sqDist] at hhi hlo
  apply annulus_of q w c.1 c.2 hc.1 hc.2.1.le hc.2.2.1 hc.2.2.2.le
  · have : ((RLO2 : ℕ) : ℝ) ≤ ((d2 c.1 c.2 w.1 w.2 : ℕ) : ℝ) := by rw [RLO2_real]; exact hlo
    exact_mod_cast this
  · have : ((d2 c.1 c.2 w.1 w.2 : ℕ) : ℝ) ≤ ((RHO2 : ℕ) : ℝ) := by rw [RHO2_real]; exact hhi
    exact_mod_cast this

set_option maxHeartbeats 4000000 in
/-- the bisector pre-filter passes for the pair generating a vertex near a cell point -/
theorem bisector_pass (q : Cell) (h : ℕ)
    (hh : (q.x1 - q.x0) * (q.x1 - q.x0) + (q.y1 - q.y0) * (q.y1 - q.y0) ≤ h * h)
    (c : ℕ × ℕ) (hc : inCell q c.1 c.2 = true) (z : Point)
    (h1 : |(c.1 : ℝ) - z.1| < 2) (h2 : |(c.2 : ℝ) - z.2| < 2) (s t : ℕ × ℕ)
    (hzst : sqDist z (pt s) = sqDist z (pt t)) :
    bisOK (Nat.add q.x0 q.x1) (Nat.add q.y0 q.y1) (sq (Nat.add h 6)) s t = true := by
  rw [inCell_spec] at hc
  apply bisOK_spec
  unfold sqDist pt at hzst; simp only at hzst
  simp only [nadd]; unfold sq; simp only [nmul]; push_cast
  -- notation
  set a1 : ℝ := (q.x0 : ℝ) + q.x1 - 2 * c.1
  set a2 : ℝ := (q.y0 : ℝ) + q.y1 - 2 * c.2
  set b1 : ℝ := 2 * (c.1 : ℝ) - 2 * z.1
  set b2 : ℝ := 2 * (c.2 : ℝ) - 2 * z.2
  set d1 : ℝ := (t.1 : ℝ) - s.1
  set d2' : ℝ := (t.2 : ℝ) - s.2
  have horth : (2 * z.1 - s.1 - t.1) * d1 + (2 * z.2 - s.2 - t.2) * d2' = 0 := by
    simp only [d1, d2']; nlinarith [hzst]
  have hdot : ((q.x0 : ℝ) + q.x1 - s.1 - t.1) * d1 + ((q.y0 : ℝ) + q.y1 - s.2 - t.2) * d2' =
      (a1 + b1) * d1 + (a2 + b2) * d2' := by
    simp only [a1, a2, b1, b2]; linear_combination horth
  rw [hdot]
  have hx0 : (q.x0 : ℝ) ≤ c.1 := by exact_mod_cast hc.1
  have hx1 : (c.1 : ℝ) ≤ q.x1 := by exact_mod_cast hc.2.1.le
  have hy0 : (q.y0 : ℝ) ≤ c.2 := by exact_mod_cast hc.2.2.1
  have hy1 : (c.2 : ℝ) ≤ q.y1 := by exact_mod_cast hc.2.2.2.le
  have hqx : q.x0 ≤ q.x1 := by omega
  have hqy : q.y0 ≤ q.y1 := by omega
  have hhr : ((q.x1 : ℝ) - q.x0) ^ 2 + ((q.y1 : ℝ) - q.y0) ^ 2 ≤ (h : ℝ) ^ 2 := by
    have : (((q.x1 - q.x0) * (q.x1 - q.x0) + (q.y1 - q.y0) * (q.y1 - q.y0) : ℕ) : ℝ) ≤ ((h * h : ℕ) : ℝ) := by
      exact_mod_cast hh
    push_cast [hqx, hqy] at this; nlinarith [this]
  have ha : a1 ^ 2 + a2 ^ 2 ≤ (h : ℝ) ^ 2 := by
    have e1 : a1 ^ 2 ≤ ((q.x1 : ℝ) - q.x0) ^ 2 := by
      simp only [a1]; nlinarith
    have e2 : a2 ^ 2 ≤ ((q.y1 : ℝ) - q.y0) ^ 2 := by
      simp only [a2]; nlinarith
    linarith
  have hb : b1 ^ 2 + b2 ^ 2 ≤ 32 := by
    have := sq_lt_sq' (abs_lt.mp h1).1 (abs_lt.mp h1).2
    have := sq_lt_sq' (abs_lt.mp h2).1 (abs_lt.mp h2).2
    simp only [b1, b2]; nlinarith
  have hh0 : (0 : ℝ) ≤ h := by positivity
  have hab : (a1 + b1) ^ 2 + (a2 + b2) ^ 2 ≤ ((h : ℝ) + 6) ^ 2 := by
    have hcs : (a1 * b1 + a2 * b2) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
      nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
    have hdot2 : a1 * b1 + a2 * b2 ≤ 6 * h := by
      by_contra hc'; push Not at hc'
      have : (6 * (h : ℝ)) ^ 2 < (a1 * b1 + a2 * b2) ^ 2 := by nlinarith
      nlinarith [mul_le_mul ha hb (by positivity) (by positivity)]
    nlinarith
  have hcs2 : ((a1 + b1) * d1 + (a2 + b2) * d2') ^ 2 ≤ ((a1 + b1) ^ 2 + (a2 + b2) ^ 2) * (d1 ^ 2 + d2' ^ 2) := by
    nlinarith [sq_nonneg ((a1 + b1) * d2' - (a2 + b2) * d1)]
  calc ((a1 + b1) * d1 + (a2 + b2) * d2') ^ 2 ≤ ((a1 + b1) ^ 2 + (a2 + b2) ^ 2) * (d1 ^ 2 + d2' ^ 2) := hcs2
    _ ≤ ((h : ℝ) + 6) ^ 2 * (d1 ^ 2 + d2' ^ 2) := by
        apply mul_le_mul_of_nonneg_right hab; positivity
    _ = ((h : ℝ) + 6) * ((h : ℝ) + 6) * (d1 ^ 2 + d2' ^ 2) := by ring

theorem mem_cellCands_pair (cx2 cy2 r : ℕ) (A : List (ℕ × ℕ)) (XS YS : List ℕ) (c : ℕ × ℕ)
    (hc : c ∈ pairCands cx2 cy2 r A) : c ∈ cellCands cx2 cy2 r A XS YS := by
  unfold cellCands
  simp only [List.mem_append]
  right; exact hc

/-- geometric bounds on the squared distance of two witnesses whose circles meet at `z` -/
theorem cc_L (s t : ℕ × ℕ) (hne : s ≠ t) (z : Point) (hzs : sqDist z (pt s) = RRr ^ 2)
    (hzt : sqDist z (pt t) = RRr ^ 2) : d2 s.1 s.2 t.1 t.2 ≤ FR2 ∧ 0 < d2 s.1 s.2 t.1 t.2 := by
  have hLr : ((d2 s.1 s.2 t.1 t.2 : ℕ) : ℝ) = ((t.1 : ℝ) - s.1) ^ 2 + ((t.2 : ℝ) - s.2) ^ 2 := by
    rw [d2_real]; ring
  constructor
  · have := sqDist_le_four (pt s) (pt t) z RRr (by rw [sqDist_comm]; exact hzs.le)
      (by rw [sqDist_comm]; exact hzt.le)
    rw [sqDist_pt] at this
    have h2 : ((d2 s.1 s.2 t.1 t.2 : ℕ) : ℝ) ≤ (FR2 : ℕ) := by
      rw [FR2_eq]; push_cast; unfold RRr at this; nlinarith [this]
    exact_mod_cast h2
  · rcases Nat.eq_zero_or_pos (d2 s.1 s.2 t.1 t.2) with h0 | h0
    · exfalso; apply hne
      have : ((t.1 : ℝ) - s.1) ^ 2 + ((t.2 : ℝ) - s.2) ^ 2 = 0 := by rw [← hLr, h0]; simp
      have h1 : (t.1 : ℝ) = s.1 := by nlinarith [sq_nonneg ((t.1 : ℝ) - s.1), sq_nonneg ((t.2 : ℝ) - s.2)]
      have h2 : (t.2 : ℝ) = s.2 := by nlinarith [sq_nonneg ((t.1 : ℝ) - s.1), sq_nonneg ((t.2 : ℝ) - s.2)]
      exact Prod.ext (by exact_mod_cast h1.symm) (by exact_mod_cast h2.symm)
    · exact h0

/-- the candidate set of a cell -/
def CCof (I : Inst) (q : Cell) (h : ℕ) : List (ℕ × ℕ) :=
  cellCands (Nat.add q.x0 q.x1) (Nat.add q.y0 q.y1) (sq (Nat.add h 6))
      (I.W.filter (annulus q)) (I.XS.filter (fun a => Nat.ble q.x0 a && Nat.blt a q.x1))
      (I.YS.filter (fun b => Nat.ble q.y0 b && Nat.blt b q.y1))

/-- the generation property of an integer candidate -/
def Generated (I : Inst) (n nch : ℕ) (tabs : List MT) (c : ℕ × ℕ) : Prop :=
  ∀ q h ents, cellOK I n nch tabs (packOf I.W) q h ents = true → inCell q c.1 c.2 = true →
    c ∈ inCellL q (CCof I q h)

theorem mem_XS_cell (XS : List ℕ) (q : Cell) (a : ℕ) (ha : a ∈ XS) (h0 : q.x0 ≤ a) (h1 : a < q.x1) :
    a ∈ XS.filter (fun a => Nat.ble q.x0 a && Nat.blt a q.x1) := by
  rw [List.mem_filter]; refine ⟨ha, ?_⟩
  rw [Bool.and_eq_true, nble, nblt, decide_eq_true_iff, decide_eq_true_iff]; exact ⟨h0, h1⟩

theorem mem_YS_cell (YS : List ℕ) (q : Cell) (b : ℕ) (hb : b ∈ YS) (h0 : q.y0 ≤ b) (h1 : b < q.y1) :
    b ∈ YS.filter (fun b => Nat.ble q.y0 b && Nat.blt b q.y1) := by
  rw [List.mem_filter]; refine ⟨hb, ?_⟩
  rw [Bool.and_eq_true, nble, nblt, decide_eq_true_iff, decide_eq_true_iff]; exact ⟨h0, h1⟩

theorem mem_W_annulus (W : List (ℕ × ℕ)) (q : Cell) (w : ℕ × ℕ) (hw : w ∈ W) (ha : annulus q w = true) :
    w ∈ W.filter (annulus q) := List.mem_filter.mpr ⟨hw, ha⟩

/-- pair case of the vertex-to-candidate step (fixed enumeration order `[s, t] <+ W`) -/
theorem cand_pair (I : Inst) (n nch : ℕ) (tabs : List MT) (hOK : InstOK I n nch tabs)
    (s t : ℕ × ℕ) (hst : [s, t].Sublist I.W) (hne : s ≠ t) (z : Point)
    (hzs : sqDist z (pt s) = RRr ^ 2) (hzt : sqDist z (pt t) = RRr ^ 2) :
    ∃ c : ℕ × ℕ, |(c.1 : ℝ) - z.1| < 2 ∧ |(c.2 : ℝ) - z.2| < 2 ∧ Generated I n nch tabs c := by
  have hsW : s ∈ I.W := hst.subset (by simp)
  have htW : t ∈ I.W := hst.subset (by simp)
  have hs := hOK.hW s hsW
  have ht := hOK.hW t htW
  obtain ⟨hL1, hL2⟩ := cc_L s t hne z hzs hzt
  set k := Nat.sqrt (ccN (d2 s.1 s.2 t.1 t.2))
  obtain ⟨c, hc, h1, h2⟩ := cc_close s t ⟨hs.1, hs.2.2.1⟩ ⟨ht.1, ht.2.2.1⟩ hne z hzs hzt k
    ((isIsq_iff _ _).mpr rfl)
  refine ⟨c, h1, h2, fun q h ents hok hin => ?_⟩
  obtain ⟨hh, hnos⟩ := cellOK_facts I n nch tabs _ q h ents hok
  rw [mem_inCellL]; refine ⟨?_, hin⟩
  have hsA : annulus q s = true := annulus_pass q s c hin z h1 h2 hzs
  have htA : annulus q t = true := annulus_pass q t c hin z h1 h2 hzt
  have hsubA := sublist_filter_pair I.W (annulus q) s t hst hsA htA
  have hbis := bisector_pass q h hh c hin z h1 h2 s t (by rw [hzs, hzt])
  have hsub : ∀ p ∈ ccCands s t, p ∈ CCof I q h := fun p hp =>
    mem_cellCands_pair _ _ _ _ _ _ p (pairCands_sub _ _ _ _ s t hsubA hbis p hp)
  have hnos' : ∀ p ∈ ccCands s t, p.1 ≠ 0 := fun p hp => hnos p (hsub p hp)
  rw [← ccCands_exact s t hnos' hL1 hL2] at hc
  exact hsub c hc

/-- **Vertex to candidate.** -/
theorem vertex_cand (I : Inst) (n nch : ℕ) (tabs : List MT) (hOK : InstOK I n nch tabs)
    (K : LCons) (ctrW : List (ℕ × ℕ)) (hctr : K.ctr = ctrW.map pt) (hctrW : ∀ w ∈ ctrW, w ∈ I.W)
    (hx : ∀ v ∈ K.xu ++ K.xl, ∃ a ∈ I.XS, v = a) (hy : ∀ v ∈ K.yu ++ K.yl, ∃ b ∈ I.YS, v = b)
    (z : Point)
    (htype : ((z.1 ∈ K.xu ∨ z.1 ∈ K.xl) ∧ (z.2 ∈ K.yu ∨ z.2 ∈ K.yl)) ∨
       ((z.1 ∈ K.xu ∨ z.1 ∈ K.xl) ∧ ∃ w ∈ K.ctr, sqDist z w = RRr ^ 2 ∧ w.2 ≤ z.2) ∨
       ((z.2 ∈ K.yu ∨ z.2 ∈ K.yl) ∧ ∃ w ∈ K.ctr, sqDist z w = RRr ^ 2 ∧ w.1 ≤ z.1) ∨
       (∃ u ∈ K.ctr, ∃ v ∈ K.ctr, u ≠ v ∧ sqDist z u = RRr ^ 2 ∧ sqDist z v = RRr ^ 2) ∨
       (∃ w ∈ K.ctr, z = (w.1 + RRr, w.2))) :
    ∃ c : ℕ × ℕ, |(c.1 : ℝ) - z.1| < 2 ∧ |(c.2 : ℝ) - z.2| < 2 ∧ Generated I n nch tabs c := by
  have xline : (z.1 ∈ K.xu ∨ z.1 ∈ K.xl) → ∃ a ∈ I.XS, z.1 = a := fun h =>
    hx z.1 (List.mem_append.mpr h)
  have yline : (z.2 ∈ K.yu ∨ z.2 ∈ K.yl) → ∃ b ∈ I.YS, z.2 = b := fun h =>
    hy z.2 (List.mem_append.mpr h)
  have ctrpt : ∀ w ∈ K.ctr, ∃ w' ∈ I.W, w = pt w' := by
    intro w hw; rw [hctr] at hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
    exact ⟨w', hctrW w' hw', rfl⟩
  rcases htype with ⟨hX, hY⟩ | ⟨hX, w, hw, hzw, hup⟩ | ⟨hY, w, hw, hzw, hright⟩ |
      ⟨u, hu, v, hv, hne, hzu, hzv⟩ | ⟨w, hw, hzw⟩
  · -- corner
    obtain ⟨a, ha, hza⟩ := xline hX
    obtain ⟨b, hb, hzb⟩ := yline hY
    refine ⟨(a, b), by simp [hza], by simp [hzb], fun q h ents hok hin => ?_⟩
    rw [mem_inCellL]; refine ⟨?_, hin⟩
    rw [inCell_spec] at hin
    exact mem_cellCands_corner _ _ _ _ _ _ a b (mem_XS_cell _ q a ha hin.1 hin.2.1)
      (mem_YS_cell _ q b hb hin.2.2.1 hin.2.2.2)
  · -- vertical line
    obtain ⟨a, ha, hza⟩ := xline hX
    obtain ⟨w', hw', rfl⟩ := ctrpt w hw
    set k := Nat.sqrt (Nat.sub R2 (sq (adiff a w'.1)))
    obtain ⟨he1, hclose⟩ := vl_close a w' z hza hzw hup k ((isIsq_iff _ _).mpr rfl)
    refine ⟨(a, Nat.add w'.2 k), by simp [hza], hclose, fun q h ents hok hin => ?_⟩
    obtain ⟨_, hnos⟩ := cellOK_facts I n nch tabs _ q h ents hok
    rw [mem_inCellL]; refine ⟨?_, hin⟩
    have hA : annulus q w' = true := annulus_pass q w' _ hin z (by simp [hza]) hclose hzw
    rw [inCell_spec] at hin
    have hsub : ∀ p ∈ vlCand a w', p ∈ CCof I q h := fun p hp =>
      mem_cellCands_vl _ _ _ _ _ _ a w' (mem_XS_cell _ q a ha hin.1 hin.2.1)
        (mem_W_annulus _ q w' hw' hA) p hp
    exact hsub _ ((vlCand_exact a w' (fun p hp => hnos p (hsub p hp)) he1).symm ▸ List.mem_singleton_self _)
  · -- horizontal line
    obtain ⟨b, hb, hzb⟩ := yline hY
    obtain ⟨w', hw', rfl⟩ := ctrpt w hw
    set k := Nat.sqrt (Nat.sub R2 (sq (adiff b w'.2)))
    obtain ⟨he1, hclose⟩ := hl_close b w' z hzb hzw hright k ((isIsq_iff _ _).mpr rfl)
    refine ⟨(Nat.add w'.1 k, b), hclose, by simp [hzb], fun q h ents hok hin => ?_⟩
    obtain ⟨_, hnos⟩ := cellOK_facts I n nch tabs _ q h ents hok
    rw [mem_inCellL]; refine ⟨?_, hin⟩
    have hA : annulus q w' = true := annulus_pass q w' _ hin z hclose (by simp [hzb]) hzw
    rw [inCell_spec] at hin
    have hsub : ∀ p ∈ hlCand b w', p ∈ CCof I q h := fun p hp =>
      mem_cellCands_hl _ _ _ _ _ _ b w' (mem_YS_cell _ q b hb hin.2.2.1 hin.2.2.2)
        (mem_W_annulus _ q w' hw' hA) p hp
    exact hsub _ ((hlCand_exact b w' (fun p hp => hnos p (hsub p hp)) he1).symm ▸ List.mem_singleton_self _)
  · -- two circles
    obtain ⟨u', hu', rfl⟩ := ctrpt u hu
    obtain ⟨v', hv', rfl⟩ := ctrpt v hv
    have hne' : u' ≠ v' := fun h => hne (by rw [h])
    rcases sublist_pair_of_mem I.W u' v' hu' hv' hne' with h | h
    · exact cand_pair I n nch tabs hOK u' v' h hne' z hzu hzv
    · exact cand_pair I n nch tabs hOK v' u' h (Ne.symm hne') z hzv hzu
  · -- rightmost point
    obtain ⟨w', hw', rfl⟩ := ctrpt w hw
    have hzw' : sqDist z (pt w') = RRr ^ 2 := by
      rw [hzw]; unfold sqDist pt; simp only; ring
    refine ⟨(Nat.add w'.1 RR, w'.2), ?_, ?_, fun q h ents hok hin => ?_⟩
    · rw [hzw]; simp [pt, RRr]
    · rw [hzw]; simp [pt]
    · rw [mem_inCellL]; refine ⟨?_, hin⟩
      have hA : annulus q w' = true := annulus_pass q w' _ hin z
        (by rw [hzw]; simp [pt, RRr]) (by rw [hzw]; simp [pt]) hzw'
      exact mem_cellCands_ext _ _ _ _ _ _ w' (mem_W_annulus _ q w' hw' hA)

/-! ## Eligibility bits -/

theorem elig_testBit (I : Inst) (X Y g : ℕ) (hq : I.inQ = true → inQ2 X Y = true) :
    (eligMask I X Y).testBit g = ((eligList I X Y).getD g 0).testBit 0 := by
  rw [eligMask_eq]
  have hc : (I.inQ && !inQ2 X Y) = false := by
    cases hI : I.inQ
    · rfl
    · rw [hq hI]; rfl
  rw [hc, Bool.cond_false]
  have := testBit_packW 1 _ (eligList_bits I X Y) g 0 (by norm_num)
  rw [show 1 * g + 0 = g by ring] at this
  exact this

theorem cond_testBit0 (b : Bool) : (bif b then 1 else 0).testBit 0 = b := by cases b <;> rfl

theorem elig_bit_anchor (I : Inst) (X Y g : ℕ) (hg : g < 9) (hq : I.inQ = true → inQ2 X Y = true)
    (hd : d2 X Y (ancX g) (ancY g) ≤ RHO2) : (eligMask I X Y).testBit g = true := by
  rw [elig_testBit I X Y g hq]
  have hb : Nat.ble (d2 X Y (ancX g) (ancY g)) RHO2 = true := by rw [nble]; exact decide_eq_true hd
  interval_cases g <;> simp only [eligList, List.getD_cons_zero, List.getD_cons_succ, cond_testBit0] <;>
    exact hb

theorem elig_bit_E (I : Inst) (X Y : ℕ) (hq : I.inQ = true → inQ2 X Y = true)
    (he : inEbox I X Y = true) : (eligMask I X Y).testBit 9 = true := by
  rw [elig_testBit I X Y 9 hq]
  simp only [eligList, List.getD_cons_zero, List.getD_cons_succ, cond_testBit0]
  exact he

theorem inQ2_of (X Y : ℕ) (z : Point) (h1 : |(X : ℝ) - z.1| < 2) (h2 : |(Y : ℝ) - z.2| < 2)
    (hz : inQr z) : inQ2 X Y = true := by
  unfold inQ2 inQr at *
  obtain ⟨a, b, c, d⟩ := hz
  rw [abs_lt] at h1 h2
  simp only [Bool.and_eq_true, nble, nadd, decide_eq_true_eq]
  have hO : ((OFF : ℕ) : ℝ) = 524288 := by unfold OFF; norm_num
  have hD : ((OFF + DD : ℕ) : ℝ) = 1524288 := by unfold OFF DD; norm_num
  rw [hO] at a c; rw [hD] at b d
  have e1 : (OFF : ℕ) = 524288 := rfl
  have e2 : (DD : ℕ) = 1000000 := rfl
  rw [e1, e2]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · have : (524288 : ℝ) < X + 2 := by linarith
    exact_mod_cast (show (524288 : ℝ) ≤ ((X + 2 : ℕ) : ℝ) by push_cast; linarith)
  · exact_mod_cast (show ((X : ℕ) : ℝ) ≤ ((524288 + 1000000 + 2 : ℕ) : ℝ) by push_cast; linarith)
  · exact_mod_cast (show (524288 : ℝ) ≤ ((Y + 2 : ℕ) : ℝ) by push_cast; linarith)
  · exact_mod_cast (show ((Y : ℕ) : ℝ) ≤ ((524288 + 1000000 + 2 : ℕ) : ℝ) by push_cast; linarith)

/-! ## One group: domination of the true mask by a domain mask -/

theorem ite_pos' {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]
theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

set_option maxHeartbeats 8000000 in
theorem group_dom (I : Inst) (n nch : ℕ) (tabs : List MT) (lo st G : ℕ)
    (hOK : InstOK I n nch tabs) (hgrid : GridOK I lo st G)
    (hcells : ∀ i < G, ∀ j < G, ∃ h ents, cellOK I n nch tabs (packOf I.W) (cellAt lo st i j) h ents = true)
    (g : ℕ) (hg : g < 10) (Z : Point) (hreg : GroupReg I g Z) :
    ∃ m ∈ (tabs.getD g MT.e).leaves,
      (∀ j < n, sqDist Z (wpt I j) ≤ RRr ^ 2 → m.testBit j = true) ∧
      (∀ k < I.lay.length, Viol (bxOf I k g) Z → m.testBit (n + k) = true) := by
  classical
  have hR : RRr = 218240 := RR_real
  have hOr : ((OFF : ℕ) : ℝ) = 524288 := by unfold OFF; norm_num
  have hODr : ((OFF + DD : ℕ) : ℝ) = 1524288 := by unfold OFF DD; norm_num
  have hr : GroupReg I g Z := hreg
  unfold GroupReg at hr
  -- the chosen closed violated sides
  set L := I.lay.length
  let V1 := fun k => (bxOf I k g).1 ≠ 0 ∧ Z.1 < (bxOf I k g).1
  let V2 := fun k => (bxOf I k g).2.1 ≠ 0 ∧ ((bxOf I k g).2.1 : ℝ) < Z.1
  let V3 := fun k => (bxOf I k g).2.2.1 ≠ 0 ∧ Z.2 < (bxOf I k g).2.2.1
  let V4 := fun k => (bxOf I k g).2.2.2 ≠ 0 ∧ ((bxOf I k g).2.2.2 : ℝ) < Z.2
  let xuF : List ℝ := (List.range L).filterMap fun k => if V1 k then some ((bxOf I k g).1 : ℝ) else none
  let xlF : List ℝ := (List.range L).filterMap fun k =>
    if ¬ V1 k ∧ V2 k then some ((bxOf I k g).2.1 : ℝ) else none
  let yuF : List ℝ := (List.range L).filterMap fun k =>
    if ¬ V1 k ∧ ¬ V2 k ∧ V3 k then some ((bxOf I k g).2.2.1 : ℝ) else none
  let ylF : List ℝ := (List.range L).filterMap fun k =>
    if ¬ V1 k ∧ ¬ V2 k ∧ ¬ V3 k ∧ V4 k then some ((bxOf I k g).2.2.2 : ℝ) else none
  let xu0 : List ℝ := if g < 9 then (if I.inQ = true then [((OFF + DD : ℕ) : ℝ)] else []) else [(I.ex1 : ℝ)]
  let xl0 : List ℝ := if g < 9 then (if I.inQ = true then [((OFF : ℕ) : ℝ)] else []) else [(I.ex0 : ℝ)]
  let yu0 : List ℝ := if g < 9 then (if I.inQ = true then [((OFF + DD : ℕ) : ℝ)] else []) else [(I.ey1 : ℝ)]
  let yl0 : List ℝ := if g < 9 then (if I.inQ = true then [((OFF : ℕ) : ℝ)] else []) else [(I.ey0 : ℝ)]
  let ctrW := I.W.filter fun w => decide (sqDist Z (pt w) ≤ RRr ^ 2)
  let K : LCons := ⟨ctrW.map pt, xu0 ++ xuF, xl0 ++ xlF, yu0 ++ yuF, yl0 ++ ylF⟩
  have hctrW : ∀ w ∈ ctrW, w ∈ I.W := fun w hw => (List.mem_filter.mp hw).1
  have hmemF : ∀ (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) (v : ℝ),
      v ∈ (List.range L).filterMap (fun k => if P k then some (f k) else none) ↔
        ∃ k < L, P k ∧ f k = v := by
    intro P _ f v
    simp only [List.mem_filterMap, List.mem_range, Option.ite_none_right_eq_some, Option.some.injEq]
  have hb0 : ∀ (l : List ℝ) (a : ℝ) (x : ℝ), (l = [] ∨ l = [x]) → a ∈ l → a = x := by
    rintro l a x (rfl | rfl) ha
    · simp at ha
    · exact List.mem_singleton.mp ha
  -- the anchor of an anchor group is a centre
  have hanc_ctr : g < 9 → pt (ancX g, ancY g) ∈ K.ctr := by
    intro hg9
    rw [ite_pos' hg9] at hr
    exact List.mem_map.mpr ⟨(ancX g, ancY g), List.mem_filter.mpr ⟨hOK.hanc g hg9,
      by rw [decide_eq_true_iff]; exact hr.1⟩, rfl⟩
  -- feasibility of Z
  have hZ : K.feas (RRr ^ 2) Z := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      exact (decide_eq_true_iff.mp (List.mem_filter.mp hw').2)
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · by_cases h9 : g < 9
        · rw [ite_pos' h9] at hr
          by_cases hq : I.inQ = true
          · have : a = ((OFF + DD : ℕ) : ℝ) := by
              simp only [xu0, ite_pos' h9, ite_pos' hq] at ha; exact List.mem_singleton.mp ha
            rw [this]; exact (hr.2 hq).2.1
          · simp only [xu0, ite_pos' h9, ite_neg' hq] at ha; simp at ha
        · rw [ite_neg' h9] at hr
          have : a = (I.ex1 : ℝ) := by
            simp only [xu0, ite_neg' h9] at ha; exact List.mem_singleton.mp ha
          rw [this]; exact hr.2.1
      · obtain ⟨k, _, hv, rfl⟩ := (hmemF _ _ _).mp ha; exact hv.2.le
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · by_cases h9 : g < 9
        · rw [ite_pos' h9] at hr
          by_cases hq : I.inQ = true
          · have : a = ((OFF : ℕ) : ℝ) := by
              simp only [xl0, ite_pos' h9, ite_pos' hq] at ha; exact List.mem_singleton.mp ha
            rw [this]; exact (hr.2 hq).1
          · simp only [xl0, ite_pos' h9, ite_neg' hq] at ha; simp at ha
        · rw [ite_neg' h9] at hr
          have : a = (I.ex0 : ℝ) := by
            simp only [xl0, ite_neg' h9] at ha; exact List.mem_singleton.mp ha
          rw [this]; exact hr.1
      · obtain ⟨k, _, hv, rfl⟩ := (hmemF _ _ _).mp ha; exact hv.2.2.le
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · by_cases h9 : g < 9
        · rw [ite_pos' h9] at hr
          by_cases hq : I.inQ = true
          · have : b = ((OFF + DD : ℕ) : ℝ) := by
              simp only [yu0, ite_pos' h9, ite_pos' hq] at hb; exact List.mem_singleton.mp hb
            rw [this]; exact (hr.2 hq).2.2.2
          · simp only [yu0, ite_pos' h9, ite_neg' hq] at hb; simp at hb
        · rw [ite_neg' h9] at hr
          have : b = (I.ey1 : ℝ) := by
            simp only [yu0, ite_neg' h9] at hb; exact List.mem_singleton.mp hb
          rw [this]; exact hr.2.2.2
      · obtain ⟨k, _, hv, rfl⟩ := (hmemF _ _ _).mp hb; exact hv.2.2.2.le
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · by_cases h9 : g < 9
        · rw [ite_pos' h9] at hr
          by_cases hq : I.inQ = true
          · have : b = ((OFF : ℕ) : ℝ) := by
              simp only [yl0, ite_pos' h9, ite_pos' hq] at hb; exact List.mem_singleton.mp hb
            rw [this]; exact (hr.2 hq).2.2.1
          · simp only [yl0, ite_pos' h9, ite_neg' hq] at hb; simp at hb
        · rw [ite_neg' h9] at hr
          have : b = (I.ey0 : ℝ) := by
            simp only [yl0, ite_neg' h9] at hb; exact List.mem_singleton.mp hb
          rw [this]; exact hr.2.2.1
      · obtain ⟨k, _, hv, rfl⟩ := (hmemF _ _ _).mp hb; exact hv.2.2.2.2.le
  -- boundedness
  have hancX : g < 9 → (ancX g : ℝ) ≤ 1524288 ∧ (ancY g : ℝ) ≤ 1524288 ∧ (524288 : ℝ) ≤ ancX g ∧
      (524288 : ℝ) ≤ ancY g := by
    intro h9
    have e1 : ancX g ≤ 1524288 := by unfold ancX OFF; simp only [nadd, nmul, ndiv]; omega
    have e2 : ancY g ≤ 1524288 := by unfold ancY OFF; simp only [nadd, nmul, nmod]; omega
    have e3 : 524288 ≤ ancX g := by unfold ancX OFF; simp only [nadd, nmul, ndiv]; omega
    have e4 : 524288 ≤ ancY g := by unfold ancY OFF; simp only [nadd, nmul, nmod]; omega
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e3, by exact_mod_cast e4⟩
  have hEb := hOK.hEbox
  have hEr : (524288 : ℝ) ≤ I.ex0 ∧ (I.ex1 : ℝ) ≤ 1524288 ∧ (524288 : ℝ) ≤ I.ey0 ∧ (I.ey1 : ℝ) ≤ 1524288 := by
    have e1 : (OFF : ℕ) = 524288 := rfl
    have e2 : (OFF + DD : ℕ) = 1524288 := rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_cast <;> omega
  have hlines9 : ¬ g < 9 → (∀ p : Point, K.feas (RRr ^ 2) p →
      (I.ex0 : ℝ) ≤ p.1 ∧ p.1 ≤ I.ex1 ∧ (I.ey0 : ℝ) ≤ p.2 ∧ p.2 ≤ I.ey1) := by
    intro h9 p hp
    refine ⟨hp.2.2.1 _ (List.mem_append_left _ ?_), hp.2.1 _ (List.mem_append_left _ ?_),
      hp.2.2.2.2 _ (List.mem_append_left _ ?_), hp.2.2.2.1 _ (List.mem_append_left _ ?_)⟩ <;>
      simp [xl0, xu0, yl0, yu0, ite_neg' h9]
  have hlinesQ : g < 9 → I.inQ = true → (∀ p : Point, K.feas (RRr ^ 2) p → inQr p) := by
    intro h9 hq p hp
    refine ⟨hp.2.2.1 _ (List.mem_append_left _ ?_), hp.2.1 _ (List.mem_append_left _ ?_),
      hp.2.2.2.2 _ (List.mem_append_left _ ?_), hp.2.2.2.1 _ (List.mem_append_left _ ?_)⟩ <;>
      simp [xl0, xu0, yl0, yu0, ite_pos' h9, ite_pos' hq]
  have hB : ∀ p, K.feas (RRr ^ 2) p → |p.1| ≤ 3000000 ∧ |p.2| ≤ 3000000 := by
    intro p hp
    by_cases h9 : g < 9
    · have hd := hp.1 _ (hanc_ctr h9)
      unfold sqDist pt at hd; simp only at hd
      obtain ⟨a1, a2, a3, a4⟩ := hancX h9
      rw [hR] at hd
      constructor <;> rw [abs_le] <;> constructor <;>
        nlinarith [sq_nonneg (p.1 - ancX g), sq_nonneg (p.2 - ancY g)]
    · obtain ⟨b1, b2, b3, b4⟩ := hlines9 h9 p hp
      obtain ⟨c1, c2, c3, c4⟩ := hEr
      constructor <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨z, hzf, htype⟩ := vertex K RRr (by rw [hR]; norm_num) Z hZ 3000000 hB
  -- lines are integers from the data
  have hx : ∀ v ∈ K.xu ++ K.xl, ∃ a ∈ I.XS, v = a := by
    intro v hv
    simp only [K, List.mem_append] at hv
    rcases hv with (hv | hv) | (hv | hv)
    · by_cases h9 : g < 9
      · by_cases hq : I.inQ = true
        · simp only [xu0, ite_pos' h9, ite_pos' hq, List.mem_singleton] at hv
          exact ⟨_, (hOK.hQ hq).2.1, hv⟩
        · simp [xu0, ite_pos' h9, ite_neg' hq] at hv
      · simp only [xu0, ite_neg' h9, List.mem_singleton] at hv
        exact ⟨_, hOK.hEx.2.1, hv⟩
    · obtain ⟨k, hk, hv1, rfl⟩ := (hmemF _ _ _).mp hv
      exact ⟨_, (hOK.hlay k hk g hg).1 hv1.1, rfl⟩
    · by_cases h9 : g < 9
      · by_cases hq : I.inQ = true
        · simp only [xl0, ite_pos' h9, ite_pos' hq, List.mem_singleton] at hv
          exact ⟨_, (hOK.hQ hq).1, hv⟩
        · simp [xl0, ite_pos' h9, ite_neg' hq] at hv
      · simp only [xl0, ite_neg' h9, List.mem_singleton] at hv
        exact ⟨_, hOK.hEx.1, hv⟩
    · obtain ⟨k, hk, hv1, rfl⟩ := (hmemF _ _ _).mp hv
      exact ⟨_, (hOK.hlay k hk g hg).2.1 hv1.2.1, rfl⟩
  have hy : ∀ v ∈ K.yu ++ K.yl, ∃ b ∈ I.YS, v = b := by
    intro v hv
    simp only [K, List.mem_append] at hv
    rcases hv with (hv | hv) | (hv | hv)
    · by_cases h9 : g < 9
      · by_cases hq : I.inQ = true
        · simp only [yu0, ite_pos' h9, ite_pos' hq, List.mem_singleton] at hv
          exact ⟨_, (hOK.hQ hq).2.2.2, hv⟩
        · simp [yu0, ite_pos' h9, ite_neg' hq] at hv
      · simp only [yu0, ite_neg' h9, List.mem_singleton] at hv
        exact ⟨_, hOK.hEx.2.2.2, hv⟩
    · obtain ⟨k, hk, hv1, rfl⟩ := (hmemF _ _ _).mp hv
      exact ⟨_, (hOK.hlay k hk g hg).2.2.1 hv1.2.2.1, rfl⟩
    · by_cases h9 : g < 9
      · by_cases hq : I.inQ = true
        · simp only [yl0, ite_pos' h9, ite_pos' hq, List.mem_singleton] at hv
          exact ⟨_, (hOK.hQ hq).2.2.1, hv⟩
        · simp [yl0, ite_pos' h9, ite_neg' hq] at hv
      · simp only [yl0, ite_neg' h9, List.mem_singleton] at hv
        exact ⟨_, hOK.hEx.2.2.1, hv⟩
    · obtain ⟨k, hk, hv1, rfl⟩ := (hmemF _ _ _).mp hv
      exact ⟨_, (hOK.hlay k hk g hg).2.2.2 hv1.2.2.2.1, rfl⟩
  obtain ⟨c, hc1, hc2, hgen⟩ := vertex_cand I n nch tabs hOK K ctrW rfl hctrW hx hy z htype
  have hc1' := abs_lt.mp hc1
  have hc2' := abs_lt.mp hc2
  -- position of z
  have hzQ : I.inQ = true → inQr z := by
    intro hq
    by_cases h9 : g < 9
    · exact hlinesQ h9 hq z hzf
    · obtain ⟨b1, b2, b3, b4⟩ := hlines9 h9 z hzf
      obtain ⟨c1, c2, c3, c4⟩ := hEr
      unfold inQr; rw [hOr, hODr]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hzR : (524288 : ℝ) - 218240 ≤ z.1 ∧ z.1 ≤ 1524288 + 218240 ∧
      (524288 : ℝ) - 218240 ≤ z.2 ∧ z.2 ≤ 1524288 + 218240 := by
    by_cases h9 : g < 9
    · have hd := hzf.1 _ (hanc_ctr h9)
      unfold sqDist pt at hd; simp only at hd
      obtain ⟨a1, a2, a3, a4⟩ := hancX h9
      rw [hR] at hd
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (z.1 - ancX g), sq_nonneg (z.2 - ancY g)]
    · obtain ⟨b1, b2, b3, b4⟩ := hlines9 h9 z hzf
      obtain ⟨c1, c2, c3, c4⟩ := hEr
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  -- the grid cell of the candidate
  have hgridc : lo ≤ c.1 ∧ c.1 < lo + G * st ∧ lo ≤ c.2 ∧ c.2 < lo + G * st := by
    obtain ⟨hst, hgr⟩ := hgrid
    have e1 : (OFF : ℕ) = 524288 := rfl
    have e2 : (DD : ℕ) = 1000000 := rfl
    have e3 : (RR : ℕ) = 218240 := rfl
    by_cases hq : I.inQ = true
    · rw [ite_pos' hq] at hgr
      obtain ⟨q1, q2, q3, q4⟩ := hzQ hq
      rw [hOr] at q1 q3; rw [hODr] at q2 q4
      have r1 : (lo : ℝ) + 2 ≤ 524288 := by exact_mod_cast (show lo + 2 ≤ 524288 by rw [← e1]; exact hgr.1)
      have r2 : (1524288 : ℝ) + 2 < ((lo + G * st : ℕ) : ℝ) := by
        exact_mod_cast (show 1524288 + 2 < lo + G * st by rw [show (1524288 : ℕ) = OFF + DD from rfl]; exact hgr.2)
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact_mod_cast (show (lo : ℝ) ≤ c.1 by linarith)
      · exact_mod_cast (show ((c.1 : ℕ) : ℝ) < ((lo + G * st : ℕ) : ℝ) by linarith)
      · exact_mod_cast (show (lo : ℝ) ≤ c.2 by linarith)
      · exact_mod_cast (show ((c.2 : ℕ) : ℝ) < ((lo + G * st : ℕ) : ℝ) by linarith)
    · rw [ite_neg' hq] at hgr
      obtain ⟨q1, q2, q3, q4⟩ := hzR
      have r1 : (lo : ℝ) + 218240 + 3 ≤ 524288 := by
        exact_mod_cast (show lo + 218240 + 3 ≤ 524288 by rw [← e1, ← e3]; exact hgr.1)
      have r2 : (1524288 : ℝ) + 218240 + 3 < ((lo + G * st : ℕ) : ℝ) := by
        exact_mod_cast (show 1524288 + 218240 + 3 < lo + G * st by
          rw [show (1524288 : ℕ) = OFF + DD from rfl, ← e3]; exact hgr.2)
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact_mod_cast (show (lo : ℝ) ≤ c.1 by linarith)
      · exact_mod_cast (show ((c.1 : ℕ) : ℝ) < ((lo + G * st : ℕ) : ℝ) by linarith)
      · exact_mod_cast (show (lo : ℝ) ≤ c.2 by linarith)
      · exact_mod_cast (show ((c.2 : ℕ) : ℝ) < ((lo + G * st : ℕ) : ℝ) by linarith)
  obtain ⟨i, hi, j, hj, hin⟩ := cell_of_grid lo st G c.1 c.2 hgrid.1 hgridc.1 hgridc.2.1 hgridc.2.2.1
    hgridc.2.2.2
  obtain ⟨h, ents, hok⟩ := hcells i hi j hj
  have hmem := hgen _ h ents hok hin
  -- eligibility of the candidate for group g
  have hq' : I.inQ = true → inQ2 c.1 c.2 = true := fun hq => inQ2_of c.1 c.2 z hc1 hc2 (hzQ hq)
  have helig : (eligMask I c.1 c.2).testBit g = true := by
    by_cases h9 : g < 9
    · apply elig_bit_anchor I c.1 c.2 g h9 hq'
      have hd := hzf.1 _ (hanc_ctr h9)
      have := near_slack (pt c) z (pt (ancX g, ancY g)) RRr (by rw [hR]; norm_num) hc1 hc2 hd
      have h' : ((d2 c.1 c.2 (ancX g) (ancY g) : ℕ) : ℝ) ≤ ((RHO2 : ℕ) : ℝ) := by
        rw [show d2 c.1 c.2 (ancX g) (ancY g) = d2 c.1 c.2 (ancX g, ancY g).1 (ancX g, ancY g).2 from rfl,
          d2_sqDist, RHO2_real]; exact this
      exact_mod_cast h'
    · have hg9 : g = 9 := by omega
      subst hg9
      apply elig_bit_E I c.1 c.2 hq'
      obtain ⟨b1, b2, b3, b4⟩ := hlines9 h9 z hzf
      unfold inEbox
      simp only [Bool.and_eq_true, nble, nadd, decide_eq_true_eq]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact_mod_cast (show (I.ex0 : ℝ) ≤ ((c.1 + 2 : ℕ) : ℝ) by push_cast; linarith)
      · exact_mod_cast (show ((c.1 : ℕ) : ℝ) ≤ ((I.ex1 + 2 : ℕ) : ℝ) by push_cast; linarith)
      · exact_mod_cast (show (I.ey0 : ℝ) ≤ ((c.2 + 2 : ℕ) : ℝ) by push_cast; linarith)
      · exact_mod_cast (show ((c.2 : ℕ) : ℝ) ≤ ((I.ey1 + 2 : ℕ) : ℝ) by push_cast; linarith)
  have hW21 : ∀ w ∈ I.W, w.1 < 2 ^ 21 ∧ w.2 < 2 ^ 21 := by
    intro w hw
    obtain ⟨a1, a2, a3, a4⟩ := hOK.hW w hw
    have : OFF + DD < 2 ^ 21 := by unfold OFF DD; norm_num
    constructor <;> omega
  obtain ⟨m, hm, hmask⟩ := cell_sound I n nch tabs (cellAt lo st i j) h ents hok hOK.hn hOK.hnch
    hOK.htabs hW21 c.1 c.2 hmem g helig
  refine ⟨m, hm, ?_, ?_⟩
  · intro jj hjj hcov
    have hjl : jj < I.W.length := by rw [hOK.hn]; exact hjj
    have hwj : I.W.getD jj (0, 0) ∈ I.W := by
      rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl
    have hin_ctr : wpt I jj ∈ K.ctr :=
      List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hwj, decide_eq_true hcov⟩, rfl⟩
    have hz := hzf.1 _ hin_ctr
    have := near_slack (pt c) z (wpt I jj) RRr (by rw [hR]; norm_num) hc1 hc2 hz
    apply hmask.1 jj hjj
    have h' : ((d2 c.1 c.2 (I.W.getD jj (0, 0)).1 (I.W.getD jj (0, 0)).2 : ℕ) : ℝ) ≤ ((RHO2 : ℕ) : ℝ) := by
      rw [d2_sqDist, RHO2_real]; exact this
    exact_mod_cast h'
  · intro k hk hv
    apply hmask.2 k hk
    show flagT (bxOf I k g) c.1 c.2 = true
    unfold flagT
    simp only [Bool.or_eq_true, Bool.and_eq_true, nblt, nble, nadd, decide_eq_true_eq]
    by_cases h1 : V1 k
    · have hz := hzf.2.1 _ (List.mem_append_right _ ((hmemF _ _ _).mpr ⟨k, hk, h1, rfl⟩))
      left; left; left
      refine ⟨Nat.pos_of_ne_zero h1.1, ?_⟩
      exact_mod_cast (show ((c.1 : ℕ) : ℝ) ≤ (((bxOf I k g).1 + 2 : ℕ) : ℝ) by push_cast; linarith)
    · by_cases h2 : V2 k
      · have hz := hzf.2.2.1 _ (List.mem_append_right _ ((hmemF _ _ _).mpr ⟨k, hk, ⟨h1, h2⟩, rfl⟩))
        left; left; right
        refine ⟨Nat.pos_of_ne_zero h2.1, ?_⟩
        exact_mod_cast (show (((bxOf I k g).2.1 : ℕ) : ℝ) ≤ ((c.1 + 2 : ℕ) : ℝ) by push_cast; linarith)
      · by_cases h3 : V3 k
        · have hz := hzf.2.2.2.1 _ (List.mem_append_right _ ((hmemF _ _ _).mpr ⟨k, hk, ⟨h1, h2, h3⟩, rfl⟩))
          left; right
          refine ⟨Nat.pos_of_ne_zero h3.1, ?_⟩
          exact_mod_cast (show ((c.2 : ℕ) : ℝ) ≤ (((bxOf I k g).2.2.1 + 2 : ℕ) : ℝ) by push_cast; linarith)
        · have h4 : V4 k := by
            rcases hv with hv | hv | hv | hv
            · exact absurd hv h1
            · exact absurd hv h2
            · exact absurd hv h3
            · exact hv
          have hz := hzf.2.2.2.2 _ (List.mem_append_right _ ((hmemF _ _ _).mpr ⟨k, hk, ⟨h1, h2, h3, h4⟩, rfl⟩))
          right
          refine ⟨Nat.pos_of_ne_zero h4.1, ?_⟩
          exact_mod_cast (show (((bxOf I k g).2.2.2 : ℕ) : ℝ) ≤ ((c.2 + 2 : ℕ) : ℝ) by push_cast; linarith)

/-! ## The instance theorem -/

/-- **Instance exclusion.**  If all cell checks of a grid and the refutation check pass, then no
ten real centers (offset scaled coordinates) lie in their group regions, cover every witness at
radius `RR`, and violate every layout box. -/
theorem inst_sound (I : Inst) (n nch : ℕ) (tabs : List MT) (lo st G : ℕ)
    (hOK : InstOK I n nch tabs) (hgrid : GridOK I lo st G)
    (hcells : ∀ i < G, ∀ j < G, ∃ h ents, cellOK I n nch tabs (packOf I.W) (cellAt lo st i j) h ents = true)
    (fuel : ℕ) (js : List ℕ)
    (hcsp : (refute (2 ^ (n + I.lay.length) - 1) fuel (tabs.map MT.leaves) js).1 = true) :
    ¬ ∃ Z : ℕ → Point, (∀ g < 10, GroupReg I g (Z g)) ∧
      (∀ j < n, ∃ g < 10, sqDist (Z g) (wpt I j) ≤ RRr ^ 2) ∧
      (∀ k < I.lay.length, ∃ g < 10, Viol (bxOf I k g) (Z g)) := by
  rintro ⟨Z, hreg, hcov, hflag⟩
  classical
  have hdom := fun g (hg : g < 10) => group_dom I n nch tabs lo st G hOK hgrid hcells g hg (Z g) (hreg g hg)
  let sel : ℕ → ℕ := fun g => if hg : g < 10 then Classical.choose (hdom g hg) else 0
  have hsel : ∀ g (hg : g < 10), sel g ∈ (tabs.getD g MT.e).leaves ∧
      (∀ j < n, sqDist (Z g) (wpt I j) ≤ RRr ^ 2 → (sel g).testBit j = true) ∧
      (∀ k < I.lay.length, Viol (bxOf I k g) (Z g) → (sel g).testBit (n + k) = true) := by
    intro g hg
    simp only [sel, hg, ↓reduceDIte]
    exact Classical.choose_spec (hdom g hg)
  apply refute_sound _ fuel _ js hcsp
  refine ⟨sel, fun i hi => ?_, fun j hj => ?_⟩
  · rw [List.length_map, hOK.htabs] at hi
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hOK.htabs]; exact hi), List.getElem_map]
    have := (hsel i hi).1
    rwa [List.getD_eq_getElem _ _ (by rw [hOK.htabs]; exact hi)] at this
  · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff] at hj
    by_cases hjn : j < n
    · obtain ⟨g, hg, hc⟩ := hcov j hjn
      exact ⟨g, by rw [List.length_map, hOK.htabs]; exact hg, (hsel g hg).2.1 j hjn hc⟩
    · obtain ⟨g, hg, hv⟩ := hflag (j - n) (by omega)
      have := (hsel g hg).2.2 (j - n) (by omega) hv
      rw [show n + (j - n) = j by omega] at this
      exact ⟨g, by rw [List.length_map, hOK.htabs]; exact hg, this⟩

end P10Cert
