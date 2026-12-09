/-!
# Stage C: labeling, certificate coordinates, symmetries and the case reduction

A cover at radius `s < rBar` is projected into the square and labeled so that center `i < 9`
covers anchor `i` (distinct, since anchors are `≥ 1/2` apart and `2 s < 1/2`) and center `9` is
the remaining one.  Scaling by `10^6` and shifting by `OFF` turns a labeled cover into a solution
of the certificate constraints.  The boundary certificates (E in `[0,rBar]²`, E in
`[0,rBar] × [rBar,1/2]`) and the dihedral symmetries exclude `E` within `rBar` of a side; then
`E ∈ (rBar, 1/2]²` after reflections, and either one of the 18 neighborhoods contains the labeled
cover (`nbhd_bound`) or every layout box is violated (complement certificate).

The certificate exclusion theorems enter as hypotheses of `lower_of_certs`, which is applied
to the actual certificates in the assembly.
-/

namespace P10Optimality

open P10Cert

/-! ## Labeled covers -/

/-- a labeled cover by centers in the square (no smallness or separation condition) -/
structure PCover (s : ℝ) (d : ℕ → Point) : Prop where
  s_nonneg : 0 ≤ s
  cov : ∀ x, InSquare x → ∃ i < 10, sqDist x (d i) ≤ s ^ 2
  anc : ∀ i < 9, sqDist (anchor i) (d i) ≤ s ^ 2
  inQ : ∀ i < 10, InSquare (d i)

theorem anchor_inSquare (i : ℕ) (hi : i < 9) : InSquare (anchor i) := by
  have h1 : i / 3 ≤ 2 := by omega
  have h2 : i % 3 ≤ 2 := by omega
  have r1 : ((i / 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h1
  have r2 : ((i % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h2
  have r3 : (0 : ℝ) ≤ ((i / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have r4 : (0 : ℝ) ≤ ((i % 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold InSquare anchor
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem nat_sq_ge (a b : ℕ) (h : a ≠ b) : (1 : ℝ) ≤ ((a : ℝ) - b) ^ 2 := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    nlinarith
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    nlinarith

/-- distinct anchors are at distance at least `1/2` -/
theorem anchor_far (i j : ℕ) (hne : i ≠ j) : 1 / 4 ≤ sqDist (anchor i) (anchor j) := by
  unfold sqDist anchor
  simp only
  have e1 : (((i / 3 : ℕ) : ℝ) / 2 - ((j / 3 : ℕ) : ℝ) / 2) ^ 2 =
      (((i / 3 : ℕ) : ℝ) - ((j / 3 : ℕ) : ℝ)) ^ 2 / 4 := by ring
  have e2 : (((i % 3 : ℕ) : ℝ) / 2 - ((j % 3 : ℕ) : ℝ) / 2) ^ 2 =
      (((i % 3 : ℕ) : ℝ) - ((j % 3 : ℕ) : ℝ)) ^ 2 / 4 := by ring
  rw [e1, e2]
  have hc : i / 3 ≠ j / 3 ∨ i % 3 ≠ j % 3 := by omega
  rcases hc with hc | hc
  · have := nat_sq_ge _ _ hc
    nlinarith [sq_nonneg (((i % 3 : ℕ) : ℝ) - ((j % 3 : ℕ) : ℝ))]
  · have := nat_sq_ge _ _ hc
    nlinarith [sq_nonneg (((i / 3 : ℕ) : ℝ) - ((j / 3 : ℕ) : ℝ))]

theorem four_sq_lt (s : ℝ) (hs : 0 ≤ s) (hsr : s < rBar) : 4 * s ^ 2 < 1 / 4 := by
  have h := two_rBar_lt_half
  nlinarith

/-- **Labeling.**  A cover at radius `0 ≤ s < rBar` yields a labeled cover by centers in the square. -/
theorem label (s : ℝ) (hs : 0 ≤ s) (hsr : s < rBar) (c : Fin 10 → Point) (hc : Covers s c) :
    ∃ d : ℕ → Point, PCover s d := by
  have hc' := project_cover s c hc
  have hsel : ∀ i : Fin 9, ∃ j : Fin 10, sqDist (anchor i) (proj (c j)) ≤ s ^ 2 :=
    fun i => hc' _ (anchor_inSquare i i.2)
  choose σ hσ using hsel
  have hinj : Function.Injective σ := by
    intro i j hij
    by_contra hne
    have h1 := hσ i
    have h2 := hσ j
    rw [hij] at h1
    have h4 := sqDist_le_four _ _ _ s h1 h2
    have hfar := anchor_far i j (fun h => hne (Fin.ext h))
    have := four_sq_lt s hs hsr
    linarith
  have hns : ¬ Function.Surjective σ := by
    intro h
    have := Fintype.card_le_of_surjective σ h
    simp at this
  unfold Function.Surjective at hns
  push Not at hns
  obtain ⟨e, he⟩ := hns
  let f : Fin 10 → Fin 10 := fun k => if h : (k : ℕ) < 9 then σ ⟨k, h⟩ else e
  have finj : Function.Injective f := by
    intro k k' hkk
    simp only [f] at hkk
    by_cases hk : (k : ℕ) < 9 <;> by_cases hk' : (k' : ℕ) < 9
    · simp only [hk, hk', ↓reduceDIte] at hkk
      have := hinj hkk
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · simp only [hk, hk', ↓reduceDIte] at hkk
      exact absurd hkk (he _)
    · simp only [hk, hk', ↓reduceDIte] at hkk
      exact absurd hkk.symm (he _)
    · exact Fin.ext (by omega)
  have fsurj : Function.Surjective f := Finite.surjective_of_injective finj
  let d : ℕ → Point := fun i => if h : i < 9 then proj (c (σ ⟨i, h⟩)) else proj (c e)
  have hd : ∀ k : Fin 10, d k = proj (c (f k)) := by
    intro k
    simp only [d, f]
    split_ifs <;> rfl
  refine ⟨d, hs, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := hc' x hx
    obtain ⟨k, rfl⟩ := fsurj j
    exact ⟨k, k.2, by rw [hd k]; exact hj⟩
  · intro i hi
    have := hσ ⟨i, hi⟩
    simp only [d, hi, ↓reduceDIte]
    exact this
  · intro i _
    simp only [d]
    split_ifs <;> exact proj_inSquare _

/-! ## Symmetries -/

/-- generic transfer of a labeled cover along an involutive isometry of the square -/
theorem pcover_map (s : ℝ) (d : ℕ → Point) (hP : PCover s d) (T : Point → Point) (π : ℕ → ℕ)
    (hT : ∀ p q, sqDist (T p) (T q) = sqDist p q) (hTT : ∀ p, T (T p) = p)
    (hTQ : ∀ p, InSquare p → InSquare (T p))
    (hπ : ∀ i < 10, π i < 10) (hππ : ∀ i < 10, π (π i) = i) (hπ9 : ∀ i < 9, π i < 9)
    (hA : ∀ i < 9, T (anchor (π i)) = anchor i) :
    PCover s (fun i => T (d (π i))) where
  s_nonneg := hP.s_nonneg
  cov := by
    intro x hx
    obtain ⟨i, hi, hc⟩ := hP.cov (T x) (hTQ x hx)
    refine ⟨π i, hπ i hi, ?_⟩
    show sqDist x (T (d (π (π i)))) ≤ s ^ 2
    rw [hππ i hi]
    have h := hT x (T (d i))
    rw [hTT] at h
    rw [← h]
    exact hc
  anc := by
    intro i hi
    show sqDist (anchor i) (T (d (π i))) ≤ s ^ 2
    rw [← hA i hi, hT]
    exact hP.anc _ (hπ9 i hi)
  inQ := by
    intro i hi
    exact hTQ _ (hP.inQ _ (hπ i hi))

/-- reflection `x ↦ 1 - x` -/
def reflX (p : Point) : Point := (1 - p.1, p.2)

/-- relabeling of anchors under `reflX` -/
def sigX (i : ℕ) : ℕ := if i < 9 then 3 * (2 - i / 3) + i % 3 else i

theorem reflX_anchor (i : ℕ) (hi : i < 9) : reflX (anchor (sigX i)) = anchor i := by
  unfold reflX anchor sigX
  simp only [hi, ↓reduceIte]
  have h1 : (3 * (2 - i / 3) + i % 3) / 3 = 2 - i / 3 := by omega
  have h2 : (3 * (2 - i / 3) + i % 3) % 3 = i % 3 := by omega
  rw [h1, h2]
  have h3 : i / 3 ≤ 2 := by omega
  simp only [Prod.mk.injEq, and_true]
  rw [Nat.cast_sub h3]; push_cast; ring

theorem pcover_reflX (s : ℝ) (d : ℕ → Point) (hP : PCover s d) :
    PCover s (fun i => reflX (d (sigX i))) :=
  pcover_map s d hP reflX sigX (fun p q => by unfold sqDist reflX; ring)
    (fun p => by unfold reflX; simp)
    (fun p hp => by unfold InSquare reflX at *; simp only; exact ⟨by linarith [hp.2.1], by linarith [hp.1], hp.2.2.1, hp.2.2.2⟩)
    (fun i hi => by unfold sigX; split_ifs <;> omega)
    (fun i hi => by unfold sigX; split_ifs <;> omega)
    (fun i hi => by unfold sigX; simp only [hi, ↓reduceIte]; omega)
    reflX_anchor

theorem pcover_reflY (s : ℝ) (d : ℕ → Point) (hP : PCover s d) :
    PCover s (fun i => reflY (d (sigY i))) :=
  pcover_map s d hP reflY sigY sqDist_reflY
    (fun p => by unfold reflY; simp)
    (fun p hp => by unfold InSquare reflY at *; simp only; exact ⟨hp.1, hp.2.1, by linarith [hp.2.2.2], by linarith [hp.2.2.1]⟩)
    sigY_lt sigY_sigY sigY_lt9 reflY_anchor

theorem pcover_swap (s : ℝ) (d : ℕ → Point) (hP : PCover s d) :
    PCover s (fun i => swapP (d (tauT i))) :=
  pcover_map s d hP swapP tauT sqDist_swapP
    (fun p => by unfold swapP; simp)
    (fun p hp => ⟨hp.2.2.1, hp.2.2.2, hp.1, hp.2.1⟩)
    tauT_lt tauT_tauT tauT_lt9 swapP_anchor

theorem sigX_9 : sigX 9 = 9 := by decide
theorem sigY_9 : sigY 9 = 9 := by decide
theorem tauT_9 : tauT 9 = 9 := by decide

/-! ## Certificate coordinates -/

/-- scaled and offset coordinates `X = 10^6 x + OFF` -/
def sc (p : Point) : Point := (1000000 * p.1 + ((OFF : ℕ) : ℝ), 1000000 * p.2 + ((OFF : ℕ) : ℝ))

theorem sqDist_sc (p q : Point) : sqDist (sc p) (sc q) = 1000000 ^ 2 * sqDist p q := by
  unfold sqDist sc; ring

theorem apt_sc (g : ℕ) : apt g = sc (anchor g) := by
  unfold apt sc anchor pt ancX ancY
  simp only [nadd, nmul, ndiv, nmod]
  push_cast
  ext <;> simp only <;> ring

theorem RRr_eq : RRr = 1000000 * rBar := by
  unfold RRr rBar RR; norm_num

/-- coverage of every witness of a valid instance -/
theorem wit_cover (I : Inst) (n nch : ℕ) (tabs : List MT) (hOK : InstOK I n nch tabs)
    (s : ℝ) (d : ℕ → Point) (hP : PCover s d) (hsr : s ≤ rBar) :
    ∀ j < n, ∃ g < 10, sqDist (sc (d g)) (wpt I j) ≤ RRr ^ 2 := by
  intro j hj
  have hjl : j < I.W.length := by rw [hOK.hn]; exact hj
  have hmem : I.W.getD j (0, 0) ∈ I.W := by
    rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl
  obtain ⟨a1, a2, a3, a4⟩ := hOK.hW _ hmem
  set w := I.W.getD j (0, 0) with hw
  set u : Point := (((w.1 : ℝ) - ((OFF : ℕ) : ℝ)) / 1000000, ((w.2 : ℝ) - ((OFF : ℕ) : ℝ)) / 1000000)
    with hu
  have b1 : ((OFF : ℕ) : ℝ) ≤ (w.1 : ℝ) := by exact_mod_cast a1
  have b2 : (w.1 : ℝ) ≤ ((OFF : ℕ) : ℝ) + ((DD : ℕ) : ℝ) := by exact_mod_cast a2
  have b3 : ((OFF : ℕ) : ℝ) ≤ (w.2 : ℝ) := by exact_mod_cast a3
  have b4 : (w.2 : ℝ) ≤ ((OFF : ℕ) : ℝ) + ((DD : ℕ) : ℝ) := by exact_mod_cast a4
  have hDD : ((DD : ℕ) : ℝ) = 1000000 := by unfold DD; norm_num
  have huQ : InSquare u := by
    rw [hDD] at b2 b4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hu] <;>
      first
      | exact div_nonneg (by linarith) (by norm_num)
      | exact (div_le_one (by norm_num)).mpr (by linarith)
  obtain ⟨g, hg, hc⟩ := hP.cov u huQ
  refine ⟨g, hg, ?_⟩
  have hsc : sc u = wpt I j := by
    unfold sc wpt pt
    rw [← hw]
    simp only [hu]
    ext <;> simp only <;> field_simp <;> ring
  rw [← hsc, sqDist_sc, sqDist_comm, RRr_eq]
  have hs := hP.s_nonneg
  have : s ^ 2 ≤ rBar ^ 2 := by nlinarith
  nlinarith

/-- the anchor-group constraints hold for a labeled cover at `s ≤ rBar` -/
theorem group_anchor (I : Inst) (s : ℝ) (d : ℕ → Point) (hP : PCover s d) (hsr : s ≤ rBar)
    (g : ℕ) (hg : g < 9) :
    sqDist (sc (d g)) (apt g) ≤ RRr ^ 2 ∧ (I.inQ = true → inQr (sc (d g))) := by
  constructor
  · rw [apt_sc, sqDist_sc, sqDist_comm, RRr_eq]
    have h := hP.anc g hg
    have hs := hP.s_nonneg
    have : s ^ 2 ≤ rBar ^ 2 := by nlinarith
    nlinarith
  · intro _
    obtain ⟨q1, q2, q3, q4⟩ := hP.inQ g (by omega)
    unfold inQr sc
    simp only
    push_cast
    have hDD : ((DD : ℕ) : ℝ) = 1000000 := by unfold DD; norm_num
    rw [hDD]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Applying an exclusion certificate** to a labeled cover. -/
theorem excl_apply (I : Inst) (n nch : ℕ) (tabs : List MT) (hOK : InstOK I n nch tabs)
    (hX : ¬ ∃ Z : ℕ → Point, (∀ g < 10, GroupReg I g (Z g)) ∧
      (∀ j < n, ∃ g < 10, sqDist (Z g) (wpt I j) ≤ RRr ^ 2) ∧
      (∀ k < I.lay.length, ∃ g < 10, Viol (bxOf I k g) (Z g)))
    (s : ℝ) (d : ℕ → Point) (hP : PCover s d) (hsr : s ≤ rBar)
    (hE : (I.ex0 : ℝ) ≤ (sc (d 9)).1 ∧ (sc (d 9)).1 ≤ I.ex1 ∧
      (I.ey0 : ℝ) ≤ (sc (d 9)).2 ∧ (sc (d 9)).2 ≤ I.ey1)
    (hL : ∀ k < I.lay.length, ∃ g < 10, Viol (bxOf I k g) (sc (d g))) : False := by
  apply hX
  refine ⟨fun g => sc (d g), ?_, wit_cover I n nch tabs hOK s d hP hsr, hL⟩
  intro g hg
  unfold GroupReg
  by_cases h9 : g < 9
  · simp only [h9, ↓reduceIte]
    exact group_anchor I s d hP hsr g h9
  · have : g = 9 := by omega
    subst this
    simp only [show ¬ (9 < 9) from by omega, ↓reduceIte]
    exact hE

theorem sc_fst (p : Point) : (sc p).1 = 1000000 * p.1 + 524288 := by
  unfold sc OFF; norm_num

theorem sc_snd (p : Point) : (sc p).2 = 1000000 * p.2 + 524288 := by
  unfold sc OFF; norm_num

/-! ## Boundary exclusion -/

/-- boundary certificate data: `E ∈ [0,rBar]²` -/
def BoxG1 (I : Inst) : Prop :=
  I.ex0 = 524288 ∧ I.ex1 = 742528 ∧ I.ey0 = 524288 ∧ I.ey1 = 742528 ∧ I.lay = []

/-- boundary certificate data: `E ∈ [0,rBar] × [rBar,1/2]` -/
def BoxG2 (I : Inst) : Prop :=
  I.ex0 = 524288 ∧ I.ex1 = 742528 ∧ I.ey0 = 742528 ∧ I.ey1 = 1024288 ∧ I.lay = []

/-- the exclusion statement of an instance with `n` witnesses -/
def Excl (I : Inst) (n : ℕ) : Prop :=
  ¬ ∃ Z : ℕ → Point, (∀ g < 10, GroupReg I g (Z g)) ∧
      (∀ j < n, ∃ g < 10, sqDist (Z g) (wpt I j) ≤ RRr ^ 2) ∧
      (∀ k < I.lay.length, ∃ g < 10, Viol (bxOf I k g) (Z g))

/-- data of the two boundary certificates -/
structure BCerts where
  I1 : Inst
  n1 : ℕ
  c1 : ℕ
  t1 : List MT
  ok1 : InstOK I1 n1 c1 t1
  box1 : BoxG1 I1
  x1 : Excl I1 n1
  I2 : Inst
  n2 : ℕ
  c2 : ℕ
  t2 : List MT
  ok2 : InstOK I2 n2 c2 t2
  box2 : BoxG2 I2
  x2 : Excl I2 n2

theorem rBar_val : rBar = 218240 / 1000000 := rfl

/-- `E` within `rBar` of the left side and in the lower half: excluded -/
theorem left_low (B : BCerts) (s : ℝ) (d : ℕ → Point) (hP : PCover s d) (hsr : s ≤ rBar)
    (hx : (d 9).1 ≤ rBar) (hy : (d 9).2 ≤ 1 / 2) : False := by
  obtain ⟨q1, q2, q3, q4⟩ := hP.inQ 9 (by norm_num)
  rw [rBar_val] at hx
  by_cases hy' : (d 9).2 ≤ rBar
  · rw [rBar_val] at hy'
    obtain ⟨e0, e1, e2, e3, e4⟩ := B.box1
    refine excl_apply B.I1 B.n1 B.c1 B.t1 B.ok1 B.x1 s d hP hsr ?_ ?_
    · rw [e0, e1, e2, e3, sc_fst, sc_snd]; push_cast
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro k hk; rw [e4] at hk; simp at hk
  · push Not at hy'
    rw [rBar_val] at hy'
    obtain ⟨e0, e1, e2, e3, e4⟩ := B.box2
    refine excl_apply B.I2 B.n2 B.c2 B.t2 B.ok2 B.x2 s d hP hsr ?_ ?_
    · rw [e0, e1, e2, e3, sc_fst, sc_snd]; push_cast
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro k hk; rw [e4] at hk; simp at hk

/-- `E` within `rBar` of the left side: excluded -/
theorem left_strip (B : BCerts) (s : ℝ) (d : ℕ → Point) (hP : PCover s d) (hsr : s ≤ rBar)
    (hx : (d 9).1 ≤ rBar) : False := by
  by_cases hy : (d 9).2 ≤ 1 / 2
  · exact left_low B s d hP hsr hx hy
  · push Not at hy
    refine left_low B s _ (pcover_reflY s d hP) hsr ?_ ?_
    · simp only [sigY_9]; unfold reflY; exact hx
    · simp only [sigY_9]; unfold reflY; simp only; linarith

/-- **Boundary exclusion.**  `E` lies strictly inside `(rBar, 1 - rBar)²`. -/
theorem E_interior (B : BCerts) (s : ℝ) (d : ℕ → Point) (hP : PCover s d) (hsr : s ≤ rBar) :
    rBar < (d 9).1 ∧ (d 9).1 < 1 - rBar ∧ rBar < (d 9).2 ∧ (d 9).2 < 1 - rBar := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h; push Not at h
    exact left_strip B s d hP hsr h
  · by_contra h; push Not at h
    refine left_strip B s _ (pcover_reflX s d hP) hsr ?_
    simp only [sigX_9]; unfold reflX; simp only; linarith
  · by_contra h; push Not at h
    refine left_strip B s _ (pcover_swap s d hP) hsr ?_
    simp only [tauT_9]; unfold swapP; exact h
  · by_contra h; push Not at h
    have h2 := pcover_swap s _ (pcover_reflY s d hP)
    refine left_strip B s _ h2 hsr ?_
    simp only [tauT_9, sigY_9]; unfold swapP reflY; simp only; linarith

/-- **Quadrant reduction.**  After reflections, `E ∈ (rBar, 1/2]²`. -/
theorem E_quadrant (B : BCerts) (s : ℝ) (d : ℕ → Point) (hP : PCover s d) (hsr : s ≤ rBar) :
    ∃ d' : ℕ → Point, PCover s d' ∧
      rBar < (d' 9).1 ∧ (d' 9).1 ≤ 1 / 2 ∧ rBar < (d' 9).2 ∧ (d' 9).2 ≤ 1 / 2 := by
  -- first the x coordinate
  obtain ⟨d1, h1, a1, a2, a3, a4⟩ : ∃ d1 : ℕ → Point, PCover s d1 ∧
      rBar < (d1 9).1 ∧ (d1 9).1 ≤ 1 / 2 ∧ rBar < (d1 9).2 ∧ (d1 9).2 < 1 - rBar := by
    obtain ⟨b1, b2, b3, b4⟩ := E_interior B s d hP hsr
    by_cases hx : (d 9).1 ≤ 1 / 2
    · exact ⟨d, hP, b1, hx, b3, b4⟩
    · push Not at hx
      refine ⟨_, pcover_reflX s d hP, ?_⟩
      simp only [sigX_9]; unfold reflX; simp only
      exact ⟨by linarith, by linarith, b3, b4⟩
  by_cases hy : (d1 9).2 ≤ 1 / 2
  · exact ⟨d1, h1, a1, a2, a3, hy⟩
  · push Not at hy
    refine ⟨_, pcover_reflY s d1 h1, ?_⟩
    simp only [sigY_9]; unfold reflY; simp only
    exact ⟨a1, a2, by linarith, by linarith⟩

/-! ## Complement: layout boxes -/

/-- a failed box inequality is a strict violation of an active bound -/
theorem viol_of_not_inBoxR (b : ℤ × ℤ × ℤ × ℤ) (p : Point) (hp : InSquare p)
    (hb1 : b.1 < 1000000) (hb2 : 0 < b.2.1) (hb3 : b.2.2.1 < 1000000) (hb4 : 0 < b.2.2.2)
    (h : ¬ inBoxR b p) : Viol (actBox b) (sc p) := by
  obtain ⟨q1, q2, q3, q4⟩ := hp
  unfold inBoxR at h
  unfold Viol actBox actv
  rw [sc_fst, sc_snd]
  simp only
  have key : ∀ c : ℤ, 0 < c → c < 1000000 →
      (((c + 524288).toNat : ℕ) : ℝ) = (c : ℝ) + 524288 ∧ (c + 524288).toNat ≠ 0 := by
    intro c hc0 hc1
    have hnn : 0 ≤ c + 524288 := by omega
    refine ⟨?_, by omega⟩
    have := Int.toNat_of_nonneg hnn
    have h2 : (((c + 524288).toNat : ℕ) : ℝ) = (((c + 524288).toNat : ℤ) : ℝ) := by norm_cast
    rw [h2, this]; push_cast; ring
  by_cases c1 : (b.1 : ℝ) / 1000000 ≤ p.1
  · by_cases c2 : p.1 ≤ (b.2.1 : ℝ) / 1000000
    · by_cases c3 : (b.2.2.1 : ℝ) / 1000000 ≤ p.2
      · by_cases c4 : p.2 ≤ (b.2.2.2 : ℝ) / 1000000
        · exact absurd ⟨c1, c2, c3, c4⟩ h
        · -- top bound violated
          push Not at c4
          have hlt : b.2.2.2 < 1000000 := by
            have : (b.2.2.2 : ℝ) < 1000000 := by
              have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 1000000)).mp c4; linarith
            exact_mod_cast this
          obtain ⟨k1, k2⟩ := key _ hb4 hlt
          right; right; right
          simp only [hb4, hlt, and_self, ↓reduceIte]
          refine ⟨k2, ?_⟩
          rw [k1]
          have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 1000000)).mp c4
          linarith
      · -- bottom bound violated
        push Not at c3
        have hpos : 0 < b.2.2.1 := by
          have : (0 : ℝ) < b.2.2.1 := by
            have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)).mp c3; linarith
          exact_mod_cast this
        obtain ⟨k1, k2⟩ := key _ hpos hb3
        right; right; left
        simp only [hpos, hb3, and_self, ↓reduceIte]
        refine ⟨k2, ?_⟩
        rw [k1]
        have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)).mp c3
        linarith
    · -- right bound violated
      push Not at c2
      have hlt : b.2.1 < 1000000 := by
        have : (b.2.1 : ℝ) < 1000000 := by
          have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 1000000)).mp c2; linarith
        exact_mod_cast this
      obtain ⟨k1, k2⟩ := key _ hb2 hlt
      right; left
      simp only [hb2, hlt, and_self, ↓reduceIte]
      refine ⟨k2, ?_⟩
      rw [k1]
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 1000000)).mp c2
      linarith
  · -- left bound violated
    push Not at c1
    have hpos : 0 < b.1 := by
      have : (0 : ℝ) < b.1 := by
        have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)).mp c1; linarith
      exact_mod_cast this
    obtain ⟨k1, k2⟩ := key _ hpos hb1
    left
    simp only [hpos, hb1, and_self, ↓reduceIte]
    refine ⟨k2, ?_⟩
    rw [k1]
    have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)).mp c1
    linarith

/-- all lower bounds of the layout boxes are below `10^6` and all upper bounds are positive -/
theorem layZ_bounds : ∀ k < 18, ∀ g < 10,
    ((layZ.getD k []).getD g (0, 0, 0, 0)).1 < 1000000 ∧ 0 < ((layZ.getD k []).getD g (0, 0, 0, 0)).2.1 ∧
    ((layZ.getD k []).getD g (0, 0, 0, 0)).2.2.1 < 1000000 ∧
    0 < ((layZ.getD k []).getD g (0, 0, 0, 0)).2.2.2 := by
  decide +kernel

theorem actBox_zero : actBox (0, 0, 0, 0) = (0, 0, 0, 0) := by decide

theorem layN_getD (k g : ℕ) :
    (layN.getD k []).getD g (0, 0, 0, 0) = actBox ((layZ.getD k []).getD g (0, 0, 0, 0)) := by
  unfold layN
  have h1 : ([] : List (ℕ × ℕ × ℕ × ℕ)) = List.map actBox [] := rfl
  rw [h1, List.getD_map, ← actBox_zero, List.getD_map]

theorem layN_length : layN.length = 18 := by decide +kernel

/-- complement certificate data: `E ∈ [rBar, 1/2]²`, centers in the square, the 18 layouts -/
def BoxG3 (I : Inst) : Prop :=
  I.ex0 = 742528 ∧ I.ex1 = 1024288 ∧ I.ey0 = 742528 ∧ I.ey1 = 1024288 ∧ I.lay = layN

/-- **The reduction.**  Given the three exclusion certificates, every feasible radius is at least
`rStar`. -/
theorem lower_of_certs (B : BCerts) (I3 : Inst) (n3 c3 : ℕ) (t3 : List MT)
    (ok3 : InstOK I3 n3 c3 t3) (box3 : BoxG3 I3) (x3 : Excl I3 n3) :
    ∀ s, FeasibleSquare s → rStar ≤ s := by
  intro s ⟨hs, c, hc⟩
  by_contra hlt
  push Not at hlt
  have hsr : s < rBar := lt_trans hlt rStar_lt_rBar
  obtain ⟨d0, hP0⟩ := label s hs hsr c hc
  obtain ⟨d, hP, e1, e2, e3, e4⟩ := E_quadrant B s d0 hP0 hsr.le
  have h11 := rBar_lt
  by_cases hN : ∃ k < 18, ∀ g < 10, inBoxR ((layZ.getD k []).getD g (0, 0, 0, 0)) (d g)
  · obtain ⟨k, hk, hin⟩ := hN
    have hL : LCover s d :=
      ⟨hs, by linarith, hP.cov, hP.anc, hP.inQ, ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    have := nbhd_bound s d hL k hk hin
    linarith
  · push Not at hN
    obtain ⟨f0, f1, f2, f3, f4⟩ := box3
    refine excl_apply I3 n3 c3 t3 ok3 x3 s d hP hsr.le ?_ ?_
    · rw [f0, f1, f2, f3, sc_fst, sc_snd]; push_cast
      rw [rBar_val] at e1 e3
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro k hk
      rw [f4, layN_length] at hk
      obtain ⟨g, hg, hng⟩ := hN k hk
      refine ⟨g, hg, ?_⟩
      unfold bxOf
      rw [f4, layN_getD]
      obtain ⟨b1, b2, b3, b4⟩ := layZ_bounds k hk g hg
      exact viol_of_not_inBoxR _ _ (hP.inQ g hg) b1 b2 b3 b4 hng

end P10Optimality
