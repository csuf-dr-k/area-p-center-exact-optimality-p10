/-!
# Stage F (soundness, part 4): the refutation checker for the finite relaxation

`Feas full doms`: one mask per domain such that every requirement bit of `full` is set in some
selected mask.  If `refute` returns `true`, no such selection exists.
-/

namespace P10Cert

def Feas (full : ℕ) (doms : List (List ℕ)) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i < doms.length, f i ∈ doms.getD i []) ∧
    ∀ j, full.testBit j = true → ∃ i < doms.length, (f i).testBit j = true

theorem testBit_orL (l : List ℕ) (j : ℕ) : (orL l).testBit j = true ↔ ∃ m ∈ l, m.testBit j = true := by
  induction l with
  | nil => simp [orL]
  | cons a l ih => rw [orL, nlor, Nat.testBit_lor, Bool.or_eq_true, ih]; simp

theorem testBit_andL (full : ℕ) (l : List ℕ) (j : ℕ) :
    (andL full l).testBit j = true ↔ full.testBit j = true ∧ ∀ m ∈ l, m.testBit j = true := by
  induction l with
  | nil => simp [andL]
  | cons a l ih =>
    simp only [andL, nland, Nat.testBit_land, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]
    tauto

theorem testBit_orExcept (U : List ℕ) (i j : ℕ) :
    (orExcept U i).testBit j = true ↔ ∃ i' < U.length, i' ≠ i ∧ (U.getD i' 0).testBit j = true := by
  induction U generalizing i with
  | nil => simp [orExcept]
  | cons u U ih =>
    cases i with
    | zero =>
      rw [orExcept, testBit_orL]
      constructor
      · rintro ⟨m, hm, hb⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
        refine ⟨k + 1, by simp; omega, by omega, ?_⟩
        rw [List.getD_cons_succ, List.getD_eq_getElem _ _ hk]; exact hb
      · rintro ⟨i', hi', hne, hb⟩
        obtain ⟨k, rfl⟩ : ∃ k, i' = k + 1 := ⟨i' - 1, by omega⟩
        rw [List.getD_cons_succ] at hb
        have hk : k < U.length := by simp at hi'; omega
        rw [List.getD_eq_getElem _ _ hk] at hb
        exact ⟨U[k], List.getElem_mem hk, hb⟩
    | succ i =>
      rw [orExcept, nlor, Nat.testBit_lor, Bool.or_eq_true, ih]
      constructor
      · rintro (h | ⟨i', hi', hne, hb⟩)
        · exact ⟨0, by simp, by omega, by rw [List.getD_cons_zero]; exact h⟩
        · exact ⟨i' + 1, by simp; omega, by omega, by rw [List.getD_cons_succ]; exact hb⟩
      · rintro ⟨i', hi', hne, hb⟩
        cases i' with
        | zero => left; rw [List.getD_cons_zero] at hb; exact hb
        | succ i' =>
          right; rw [List.getD_cons_succ] at hb; exact ⟨i', by simp at hi'; omega, by omega, hb⟩

theorem anyEmpty_spec (doms : List (List ℕ)) (h : anyEmpty doms = true) :
    ∃ i < doms.length, doms.getD i [] = [] := by
  induction doms with
  | nil => simp [anyEmpty] at h
  | cons d ds ih =>
    simp only [anyEmpty, Bool.or_eq_true, List.isEmpty_iff] at h
    rcases h with h | h
    · exact ⟨0, by simp, by simpa using h⟩
    · obtain ⟨i, hi, he⟩ := ih h
      exact ⟨i + 1, by simp; omega, by simpa using he⟩

theorem mem_filtR (r : ℕ) (d : List ℕ) (m : ℕ) :
    m ∈ filtR r d ↔ m ∈ d ∧ ∀ j, r.testBit j = true → m.testBit j = true := by
  unfold filtR
  rw [List.mem_filter, nbeq, nland, decide_eq_true_iff]
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun j hj => ?_⟩
    have := congrArg (fun x => Nat.testBit x j) h
    rw [Nat.testBit_land, hj, Bool.and_true] at this
    exact this
  · rintro ⟨hm, h⟩
    refine ⟨hm, Nat.eq_of_testBit_eq fun j => ?_⟩
    rw [Nat.testBit_land]
    cases hr : r.testBit j
    · rw [Bool.and_false]
    · rw [h j hr]; rfl

theorem getD_set_eq (l : List (List ℕ)) (i : ℕ) (x : List ℕ) (k : ℕ) (hi : i < l.length) :
    (l.set i x).getD k [] = if k = i then x else l.getD k [] := by
  split_ifs with hk
  · subst hk
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hi), List.getElem_set_self]
  · by_cases hkl : k < l.length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hkl), List.getD_eq_getElem _ _ hkl,
        List.getElem_set_ne (Ne.symm hk)]
    · rw [List.getD_eq_default _ _ (by rw [List.length_set]; omega), List.getD_eq_default _ _ (by omega)]

theorem refKids_sound (full : ℕ) (rec : List (List ℕ) → List ℕ → Bool × List ℕ) (doms : List (List ℕ))
    (U : List ℕ) (j : ℕ) :
    ∀ (is : List ℕ) (acc : Bool × List ℕ), (refKids full rec doms U j is acc).1 = true →
      acc.1 = true ∧ ∀ i ∈ is, testB (U.getD i 0) j = true →
        ∃ js, (rec (doms.set i (filtR (Nat.shiftLeft 1 j) (doms.getD i []))) js).1 = true := by
  intro is
  induction is with
  | nil => intro acc h; exact ⟨h, fun i hi => absurd hi (by simp)⟩
  | cons i is ih =>
    intro acc h
    simp only [refKids] at h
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

/-- **Refutation soundness.** -/
theorem refute_sound (full : ℕ) :
    ∀ (fuel : ℕ) (doms : List (List ℕ)) (js : List ℕ), (refute full fuel doms js).1 = true →
      ¬ Feas full doms := by
  intro fuel
  induction fuel with
  | zero => intro doms js h; simp [refute] at h
  | succ f ih =>
    intro doms js h ⟨sel, hsel, hcov⟩
    simp only [refute] at h
    -- empty domain
    cases hE : anyEmpty doms
    · rw [hE, Bool.cond_false] at h
      -- uncovered requirement
      set U := doms.map orL with hU
      have hUi : ∀ i < doms.length, ∀ j, (sel i).testBit j = true → (U.getD i 0).testBit j = true := by
        intro i hi j hj
        rw [hU, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, testBit_orL]
        have hsi := hsel i hi
        rw [List.getD_eq_getElem _ _ hi] at hsi
        exact ⟨sel i, hsi, hj⟩
      cases hC : (!(Nat.beq (Nat.land (orL U) full) full))
      · rw [hC, Bool.cond_false] at h
        set F := forcedL full U with hF
        have hUlen : U.length = doms.length := by simp [hU]
        cases hP : propChanges full doms F
        · rw [hP, Bool.cond_false] at h
          -- branching
          cases js with
          | nil => simp at h
          | cons j js' =>
            simp only at h
            cases hj : testB full j
            · rw [hj, Bool.cond_false] at h; simp at h
            · rw [hj, Bool.cond_true] at h
              obtain ⟨_, hkids⟩ := refKids_sound full (refute full f) doms U j _ _ h
              rw [testB_eq] at hj
              obtain ⟨i, hi, hsi⟩ := hcov j hj
              obtain ⟨js'', hr⟩ := hkids i (List.mem_range.mpr hi) (by rw [testB_eq]; exact hUi i hi j hsi)
              apply ih _ _ hr
              refine ⟨sel, fun k hk => ?_, fun j' hj' => ?_⟩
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
        · rw [hP, Bool.cond_true] at h
          apply ih _ _ h
          refine ⟨sel, fun i hi => ?_, fun j hj => ?_⟩
          · simp only [List.length_map, List.length_range] at hi
            rw [List.getD_eq_getElem _ _ (by simpa using hi)]
            simp only [List.getElem_map, List.getElem_range]
            rw [mem_filtR]
            refine ⟨hsel i hi, fun j hj => ?_⟩
            -- j is a forced requirement of group i
            rw [hF] at hj
            unfold forcedL at hj
            rw [List.getD_eq_getElem _ _ (by simp [hUlen]; exact hi)] at hj
            simp only [List.getElem_map, List.getElem_range, nxor, nland, Nat.testBit_xor,
              Nat.testBit_land] at hj
            have hjU : (U.getD i 0).testBit j = true := by
              cases h1 : (U.getD i 0).testBit j <;> simp_all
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
      · -- some requirement is not supported by any domain
        simp only [Bool.not_eq_true', nbeq, decide_eq_false_iff_not] at hC
        apply hC
        apply Nat.eq_of_testBit_eq
        intro j
        rw [nland, Nat.testBit_land]
        cases hj : full.testBit j
        · simp
        · obtain ⟨i, hi, hb⟩ := hcov j hj
          have : (orL U).testBit j = true := by
            rw [testBit_orL]
            refine ⟨U.getD i 0, ?_, hUi i hi j hb⟩
            rw [List.getD_eq_getElem _ _ (by simpa [hU] using hi)]
            exact List.getElem_mem _
          rw [this]; rfl
    · obtain ⟨i, hi, he⟩ := anyEmpty_spec doms hE
      have := hsel i hi
      rw [he] at this
      exact absurd this (List.not_mem_nil)

end P10Cert
