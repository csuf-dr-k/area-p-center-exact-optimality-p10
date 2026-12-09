/-!
# Stage F (soundness, part 7): chunked refutation

Every state of the refutation search is the initial domain list filtered by a vector `R` of
requirement sets (one per group).  `refuteC` is `refute` carrying this vector along; it stops at
*cut* vectors whose infeasibility is proven separately.  The search tree is thereby split into
chunks, each checked by its own kernel computation started from `filtDoms doms0 R`, so that no
single kernel check is too large.  `inst_soundF` is `inst_sound` with the refutation hypothesis
replaced by plain infeasibility of the relaxation (domains flattened by `MT.leavesA`).
-/

namespace P10Cert

open P10Optimality

/-- the domains `doms0` restricted by the requirement vector `R` -/
def filtDoms (doms0 : List (List ℕ)) (R : List ℕ) : List (List ℕ) :=
  (List.range doms0.length).map fun i => filtR (R.getD i 0) (doms0.getD i [])

/-- equality of lists of numerals -/
def lnEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && lnEq as bs
  | _, _ => false

/-- membership of a requirement vector in the cut list -/
def memL (R : List ℕ) : List (List ℕ) → Bool
  | [] => false
  | c :: cs => lnEq R c || memL R cs

/-- children of a branching node on requirement `j` (domains and requirement vectors) -/
def refKidsC (rec : List (List ℕ) → List ℕ → List ℕ → Bool × List ℕ) (doms : List (List ℕ))
    (R U : List ℕ) (j : ℕ) : List ℕ → Bool × List ℕ → Bool × List ℕ
  | [], acc => acc
  | i :: is, acc =>
      refKidsC rec doms R U j is
        (cond (acc.1 && testB (U.getD i 0) j)
          (rec (doms.set i (filtR (Nat.shiftLeft 1 j) (doms.getD i [])))
            (R.set i (Nat.lor (R.getD i 0) (Nat.shiftLeft 1 j))) acc.2) acc)

/-- `refute` with requirement-vector bookkeeping, stopping at cut vectors -/
def refuteC (full : ℕ) (cuts : List (List ℕ)) :
    ℕ → List (List ℕ) → List ℕ → List ℕ → Bool × List ℕ
  | 0, _, _, js => (false, js)
  | Nat.succ f, doms, R, js =>
    cond (memL R cuts) (true, js) <|
    cond (anyEmpty doms) (true, js) <|
    let U := doms.map orL
    cond (!(Nat.beq (Nat.land (orL U) full) full)) (true, js) <|
    let F := forcedL full U
    cond (propChanges full doms F)
      (refuteC full cuts f ((List.range doms.length).map fun i => filtR (F.getD i 0) (doms.getD i []))
        ((List.range doms.length).map fun i => Nat.lor (R.getD i 0) (F.getD i 0)) js) <|
    match js with
    | [] => (false, [])
    | j :: js' =>
      cond (testB full j)
        (refKidsC (refuteC full cuts f) doms R U j (List.range doms.length) (true, js'))
        (false, js')

/-- trie flattening with an accumulator (linear) -/
def MT.leavesA : MT → List ℕ → List ℕ
  | MT.e, acc => acc
  | MT.lf m, acc => m :: acc
  | MT.nd l r, acc => MT.leavesA l (MT.leavesA r acc)

/-- the domains of the relaxation -/
def tabDoms (tabs : List MT) : List (List ℕ) := tabs.map fun t => MT.leavesA t []

/-! ## Lemmas -/

theorem leavesA_eq (t : MT) : ∀ acc, MT.leavesA t acc = MT.leaves t ++ acc := by
  induction t with
  | e => intro acc; rfl
  | lf m => intro acc; rfl
  | nd l r ihl ihr => intro acc; simp only [MT.leavesA, MT.leaves, ihl, ihr, List.append_assoc]

theorem lnEq_spec : ∀ (a b : List ℕ), lnEq a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [lnEq, Bool.and_eq_true, nbeq, decide_eq_true_eq] at h
    rw [h.1, lnEq_spec as bs h.2]
  | [], _ :: _, h => by simp [lnEq] at h
  | _ :: _, [], h => by simp [lnEq] at h

theorem memL_spec (R : List ℕ) : ∀ (cs : List (List ℕ)), memL R cs = true → R ∈ cs
  | [], h => by simp [memL] at h
  | c :: cs, h => by
    simp only [memL, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [lnEq_spec R c h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (memL_spec R cs h)

theorem filtDoms_length (doms0 : List (List ℕ)) (R : List ℕ) :
    (filtDoms doms0 R).length = doms0.length := by
  simp [filtDoms]

theorem mem_filtDoms (doms0 : List (List ℕ)) (R : List ℕ) (i : ℕ) (hi : i < doms0.length) (m : ℕ) :
    m ∈ (filtDoms doms0 R).getD i [] ↔
      m ∈ doms0.getD i [] ∧ ∀ j, (R.getD i 0).testBit j = true → m.testBit j = true := by
  unfold filtDoms
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range]
  exact mem_filtR _ _ _

/-- feasibility is monotone under enlarging every domain -/
theorem feas_sub (full : ℕ) (doms doms' : List (List ℕ)) (hlen : doms'.length = doms.length)
    (hsub : ∀ i < doms.length, ∀ m ∈ doms.getD i [], m ∈ doms'.getD i []) :
    Feas full doms → Feas full doms' := by
  rintro ⟨sel, hsel, hcov⟩
  refine ⟨sel, fun i hi => ?_, fun j hj => ?_⟩
  · rw [hlen] at hi; exact hsub i hi _ (hsel i hi)
  · obtain ⟨i, hi, h⟩ := hcov j hj
    exact ⟨i, by rw [hlen]; exact hi, h⟩

theorem feas_union (doms : List (List ℕ)) (sel : ℕ → ℕ)
    (hsel : ∀ i < doms.length, sel i ∈ doms.getD i []) :
    ∀ i < doms.length, ∀ j, (sel i).testBit j = true → ((doms.map orL).getD i 0).testBit j = true := by
  intro i hi j hj
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, testBit_orL]
  have hsi := hsel i hi
  rw [List.getD_eq_getElem _ _ hi] at hsi
  exact ⟨sel i, hsi, hj⟩

/-- the support check of a feasible state passes -/
theorem feas_cover (full : ℕ) (doms : List (List ℕ)) (hF : Feas full doms) :
    Nat.land (orL (doms.map orL)) full = full := by
  obtain ⟨sel, hsel, hcov⟩ := hF
  have hUi := feas_union doms sel hsel
  apply Nat.eq_of_testBit_eq
  intro j
  rw [nland, Nat.testBit_land]
  cases hj : full.testBit j
  · simp
  · obtain ⟨i, hi, hb⟩ := hcov j hj
    have : (orL (doms.map orL)).testBit j = true := by
      rw [testBit_orL]
      refine ⟨(doms.map orL).getD i 0, ?_, hUi i hi j hb⟩
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      exact List.getElem_mem _
    rw [this]; rfl

/-- propagation preserves feasibility -/
theorem feas_prop (full : ℕ) (doms : List (List ℕ)) (hF : Feas full doms) :
    Feas full ((List.range doms.length).map fun i =>
      filtR ((forcedL full (doms.map orL)).getD i 0) (doms.getD i [])) := by
  obtain ⟨sel, hsel, hcov⟩ := hF
  have hUi := feas_union doms sel hsel
  set U := doms.map orL with hU
  have hUlen : U.length = doms.length := by simp [hU]
  refine ⟨sel, fun i hi => ?_, fun j hj => ?_⟩
  · simp only [List.length_map, List.length_range] at hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range]
    rw [mem_filtR]
    refine ⟨hsel i hi, fun j hj => ?_⟩
    unfold forcedL at hj
    rw [List.getD_eq_getElem _ _ (by simp [hUlen]; exact hi)] at hj
    simp only [List.getElem_map, List.getElem_range, nxor, nland, Nat.testBit_xor,
      Nat.testBit_land] at hj
    have hjF : full.testBit j = true := by
      cases h1 : full.testBit j <;> simp_all
    have hjO : (orExcept U i).testBit j = false := by
      cases h1 : (orExcept U i).testBit j <;> simp_all
    obtain ⟨i', hi', hb⟩ := hcov j hjF
    by_cases hii : i' = i
    · subst hii; exact hb
    · exfalso
      have : (orExcept U i).testBit j = true :=
        (testBit_orExcept U i j).mpr ⟨i', by rw [hUlen]; exact hi', hii, hUi i' hi' j hb⟩
      rw [hjO] at this; exact absurd this (by simp)
  · obtain ⟨i', hi', h'⟩ := hcov j hj
    exact ⟨i', by simp; exact hi', h'⟩

/-- branching on a requirement: some group covers it -/
theorem feas_branch (full : ℕ) (doms : List (List ℕ)) (j : ℕ) (hj : full.testBit j = true)
    (hF : Feas full doms) :
    ∃ i < doms.length, ((doms.map orL).getD i 0).testBit j = true ∧
      Feas full (doms.set i (filtR (Nat.shiftLeft 1 j) (doms.getD i []))) := by
  obtain ⟨sel, hsel, hcov⟩ := hF
  have hUi := feas_union doms sel hsel
  obtain ⟨i, hi, hsi⟩ := hcov j hj
  refine ⟨i, hi, hUi i hi j hsi, sel, fun k hk => ?_, fun j' hj' => ?_⟩
  · rw [List.length_set] at hk
    rw [getD_set_eq _ _ _ _ hi]
    split_ifs with hki
    · subst hki
      rw [mem_filtR]
      refine ⟨hsel k hk, fun j'' hj'' => ?_⟩
      rw [nshl, one_mul, Nat.testBit_two_pow] at hj''
      simp only [decide_eq_true_eq] at hj''
      subst hj''; exact hsi
    · exact hsel k hk
  · obtain ⟨i', hi', h'⟩ := hcov j' hj'
    exact ⟨i', by rw [List.length_set]; exact hi', h'⟩

theorem refKidsC_sound (rec : List (List ℕ) → List ℕ → List ℕ → Bool × List ℕ) (doms : List (List ℕ))
    (R U : List ℕ) (j : ℕ) :
    ∀ (is : List ℕ) (acc : Bool × List ℕ), (refKidsC rec doms R U j is acc).1 = true →
      acc.1 = true ∧ ∀ i ∈ is, testB (U.getD i 0) j = true →
        ∃ js, (rec (doms.set i (filtR (Nat.shiftLeft 1 j) (doms.getD i [])))
          (R.set i (Nat.lor (R.getD i 0) (Nat.shiftLeft 1 j))) js).1 = true := by
  intro is
  induction is with
  | nil => intro acc h; exact ⟨h, fun i hi => absurd hi (by simp)⟩
  | cons i is ih =>
    intro acc h
    simp only [refKidsC] at h
    obtain ⟨h1, h2⟩ := ih _ h
    by_cases ha : acc.1 = true
    · refine ⟨ha, fun i' hi' hb' => ?_⟩
      rcases List.mem_cons.mp hi' with rfl | hi'
      · rw [ha, hb', Bool.and_self, Bool.cond_true] at h1; exact ⟨acc.2, h1⟩
      · exact h2 i' hi' hb'
    · exfalso
      rw [Bool.not_eq_true] at ha
      rw [ha, Bool.false_and, Bool.cond_false, ha] at h1
      exact absurd h1 (by simp)

theorem getD_set_nat (R : List ℕ) (i : ℕ) (x : ℕ) (k : ℕ) (hi : i < R.length) :
    (R.set i x).getD k 0 = if k = i then x else R.getD k 0 := by
  split_ifs with hk
  · subst hk
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hi), List.getElem_set_self]
  · by_cases hkl : k < R.length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hkl), List.getD_eq_getElem _ _ hkl,
        List.getElem_set_ne (Ne.symm hk)]
    · rw [List.getD_eq_default _ _ (by rw [List.length_set]; omega), List.getD_eq_default _ _ (by omega)]

/-- the bookkeeping invariant: every remaining mask is an initial mask containing `R` -/
def CInv (doms0 doms : List (List ℕ)) (R : List ℕ) : Prop :=
  doms.length = doms0.length ∧ R.length = doms0.length ∧
    ∀ i < doms0.length, ∀ m ∈ doms.getD i [],
      m ∈ doms0.getD i [] ∧ ∀ j, (R.getD i 0).testBit j = true → m.testBit j = true

/-- **Soundness of the chunked refutation.** -/
theorem refuteC_sound (full : ℕ) (doms0 : List (List ℕ)) (cuts : List (List ℕ))
    (hcuts : ∀ c ∈ cuts, ¬ Feas full (filtDoms doms0 c)) :
    ∀ (fuel : ℕ) (doms : List (List ℕ)) (R js : List ℕ), CInv doms0 doms R →
      (refuteC full cuts fuel doms R js).1 = true → ¬ Feas full doms := by
  intro fuel
  induction fuel with
  | zero => intro doms R js _ h; simp [refuteC] at h
  | succ f ih =>
    intro doms R js hI h hF
    obtain ⟨hdl, hRl, hinv⟩ := hI
    simp only [refuteC] at h
    cases hM : memL R cuts
    · rw [hM, Bool.cond_false] at h
      cases hE : anyEmpty doms
      · rw [hE, Bool.cond_false] at h
        cases hC : (!(Nat.beq (Nat.land (orL (doms.map orL)) full) full))
        · rw [hC, Bool.cond_false] at h
          cases hP : propChanges full doms (forcedL full (doms.map orL))
          · rw [hP, Bool.cond_false] at h
            cases js with
            | nil => simp at h
            | cons j js' =>
              simp only at h
              cases hj : testB full j
              · rw [hj, Bool.cond_false] at h; simp at h
              · rw [hj, Bool.cond_true] at h
                obtain ⟨_, hkids⟩ := refKidsC_sound _ doms R _ j _ _ h
                rw [testB_eq] at hj
                obtain ⟨i, hi, hUi, hFi⟩ := feas_branch full _ j hj hF
                obtain ⟨js'', hr⟩ := hkids i (List.mem_range.mpr hi) (by rw [testB_eq]; exact hUi)
                have hRi : i < R.length := by rw [hRl, ← hdl]; exact hi
                refine ih _ _ _ ⟨by rw [List.length_set, hdl], by rw [List.length_set, hRl], ?_⟩ hr hFi
                intro k hk m hm
                rw [getD_set_eq _ _ _ _ hi] at hm
                rw [getD_set_nat _ _ _ _ hRi]
                split_ifs at hm ⊢ with hki
                · subst hki
                  rw [mem_filtR] at hm
                  obtain ⟨hm1, hmj⟩ := hm
                  obtain ⟨hm0, hmR⟩ := hinv k hk m hm1
                  refine ⟨hm0, fun j' hj' => ?_⟩
                  rw [nlor, Nat.testBit_lor, Bool.or_eq_true] at hj'
                  rcases hj' with hj' | hj'
                  · exact hmR j' hj'
                  · exact hmj j' hj'
                · exact hinv k hk m hm
          · rw [hP, Bool.cond_true] at h
            refine ih _ _ _ ⟨by simp [hdl], by simp [hdl], ?_⟩ h (feas_prop full _ hF)
            intro k hk m hm
            have hk' : k < doms.length := by rw [hdl]; exact hk
            rw [List.getD_eq_getElem _ _ (by simpa using hk')] at hm
            simp only [List.getElem_map, List.getElem_range] at hm
            rw [mem_filtR] at hm
            obtain ⟨hm1, hmF⟩ := hm
            obtain ⟨hm0, hmR⟩ := hinv k hk m hm1
            refine ⟨hm0, fun j' hj' => ?_⟩
            rw [List.getD_eq_getElem _ _ (by simpa using hk')] at hj'
            simp only [List.getElem_map, List.getElem_range, nlor, Nat.testBit_lor,
              Bool.or_eq_true] at hj'
            rcases hj' with hj' | hj'
            · exact hmR j' hj'
            · exact hmF j' hj'
        · exact absurd (feas_cover full _ hF) (by
            simp only [Bool.not_eq_true', nbeq, decide_eq_false_iff_not] at hC; exact hC)
      · obtain ⟨i, hi, he⟩ := anyEmpty_spec _ hE
        obtain ⟨sel, hsel, _⟩ := hF
        have := hsel i hi
        rw [he] at this
        exact absurd this List.not_mem_nil
    · apply hcuts R (memL_spec R cuts hM)
      refine feas_sub full _ _ (by rw [filtDoms_length, hdl]) ?_ hF
      intro k hk m hm
      rw [hdl] at hk
      exact (mem_filtDoms _ _ _ hk m).mpr (hinv k hk m hm)

/-- a chunk started from the state `filtDoms doms0 R` -/
theorem chunk_sound (full : ℕ) (doms0 : List (List ℕ)) (cuts : List (List ℕ))
    (hcuts : ∀ c ∈ cuts, ¬ Feas full (filtDoms doms0 c)) (fuel : ℕ) (R js : List ℕ)
    (hR : R.length = doms0.length)
    (h : (refuteC full cuts fuel (filtDoms doms0 R) R js).1 = true) :
    ¬ Feas full (filtDoms doms0 R) := by
  refine refuteC_sound full doms0 cuts hcuts fuel _ R js ⟨filtDoms_length _ _, hR, ?_⟩ h
  intro i hi m hm
  exact (mem_filtDoms _ _ _ hi m).mp hm

/-- the unrestricted state is the initial one -/
theorem feas_filtDoms_zero (full : ℕ) (doms0 : List (List ℕ)) (R : List ℕ)
    (hR : ∀ i, R.getD i 0 = 0) (hF : Feas full doms0) : Feas full (filtDoms doms0 R) := by
  refine feas_sub full _ _ (filtDoms_length _ _) ?_ hF
  intro i hi m hm
  rw [mem_filtDoms _ _ _ hi, hR i]
  exact ⟨hm, fun j hj => by simp at hj⟩

theorem csp_of_root (full : ℕ) (doms0 : List (List ℕ)) (R0 : List ℕ)
    (hR0 : R0 = List.replicate doms0.length 0) (h : ¬ Feas full (filtDoms doms0 R0)) :
    ¬ Feas full doms0 := by
  intro hF
  refine h (feas_filtDoms_zero full doms0 R0 (fun i => ?_) hF)
  rw [hR0]
  by_cases hi : i < doms0.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]
  · rw [List.getD_eq_default _ _ (by simpa using hi)]

/-- **Instance exclusion from infeasibility of the relaxation.** -/
theorem inst_soundF (I : Inst) (n nch : ℕ) (tabs : List MT) (lo st G : ℕ)
    (hOK : InstOK I n nch tabs) (hgrid : GridOK I lo st G)
    (hcells : ∀ i < G, ∀ j < G, ∃ h ents, cellOK I n nch tabs (packOf I.W) (cellAt lo st i j) h ents = true)
    (hcsp : ¬ Feas (2 ^ (n + I.lay.length) - 1) (tabDoms tabs)) :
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
  apply hcsp
  unfold tabDoms
  refine ⟨sel, fun i hi => ?_, fun j hj => ?_⟩
  · rw [List.length_map, hOK.htabs] at hi
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hOK.htabs]; exact hi), List.getElem_map,
      leavesA_eq, List.append_nil]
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
