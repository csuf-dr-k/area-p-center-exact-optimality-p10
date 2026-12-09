/-!
# Stage F (soundness, part 3): soundness of one cell check

If `cellOK` evaluates to `true`, then every candidate produced for the cell that lies in the cell
and is eligible for group `g` has its near-witness set and its triggered layout flags contained
in some mask of the group's domain `(tabs.getD g MT.e).leaves`.
-/

namespace P10Cert

theorem testB_eq (m j : ℕ) : testB m j = m.testBit j := by
  unfold testB
  rw [nbeq, nland, nshr, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]

theorem nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax
  by_cases h : a ≤ b
  · rw [nble, decide_eq_true h, Bool.cond_true, max_eq_right h]
  · rw [nble, decide_eq_false h, Bool.cond_false, max_eq_left (le_of_lt (not_le.mp h))]

theorem MT.get_mem (t : MT) (c m : ℕ) (h : t.get c = some m) : m ∈ t.leaves := by
  induction t generalizing c with
  | e => simp [MT.get] at h
  | lf m' => simp [MT.get] at h; simp [MT.leaves, h]
  | nd l r ihl ihr =>
    simp only [MT.get] at h
    simp only [MT.leaves, List.mem_append]
    cases hb : Nat.beq (Nat.mod c 2) 0
    · rw [hb, Bool.cond_false] at h; exact Or.inr (ihr _ h)
    · rw [hb, Bool.cond_true] at h; exact Or.inl (ihl _ h)

theorem MT.get_e (c : ℕ) : MT.e.get c = none := rfl

theorem mem_inCellL (q : Cell) (l : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    p ∈ inCellL q l ↔ p ∈ l ∧ inCell q p.1 p.2 = true := by
  induction l with
  | nil => simp [inCellL]
  | cons a l ih =>
    simp only [inCellL]
    cases ha : inCell q a.1 a.2
    · rw [Bool.cond_false, ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · subst h1; rw [ha] at h2; exact absurd h2 (by simp)
        · exact ⟨h1, h2⟩
    · rw [Bool.cond_true, List.mem_cons, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · subst h; exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩

theorem inCell_spec (q : Cell) (X Y : ℕ) :
    inCell q X Y = true ↔ q.x0 ≤ X ∧ X < q.x1 ∧ q.y0 ≤ Y ∧ Y < q.y1 := by
  unfold inCell
  simp only [Bool.and_eq_true, nble, nblt, decide_eq_true_eq, and_assoc]

/-- the ten eligibility bits as a list -/
def eligList (I : Inst) (X Y : ℕ) : List ℕ :=
  [cond (Nat.ble (d2 X Y 524288 524288) RHO2) 1 0,
    cond (Nat.ble (d2 X Y 524288 1024288) RHO2) 1 0,
    cond (Nat.ble (d2 X Y 524288 1524288) RHO2) 1 0,
    cond (Nat.ble (d2 X Y 1024288 524288) RHO2) 1 0,
    cond (Nat.ble (d2 X Y 1024288 1024288) RHO2) 1 0,
    cond (Nat.ble (d2 X Y 1024288 1524288) RHO2) 1 0,
    cond (Nat.ble (d2 X Y 1524288 524288) RHO2) 1 0,
    cond (Nat.ble (d2 X Y 1524288 1024288) RHO2) 1 0,
    cond (Nat.ble (d2 X Y 1524288 1524288) RHO2) 1 0,
    cond (inEbox I X Y) 1 0]

theorem eligMask_eq (I : Inst) (X Y : ℕ) :
    eligMask I X Y = cond (I.inQ && !inQ2 X Y) 0 (packW 1 (eligList I X Y)) := by
  unfold eligMask eligList
  simp only [packW, nadd, nmul]
  ring_nf

theorem cond_lt2 (b : Bool) : (bif b then 1 else 0) < 2 ^ 1 := by cases b <;> decide

theorem eligList_bits (I : Inst) (X Y : ℕ) : ∀ v ∈ eligList I X Y, v < 2 ^ 1 := by
  intro v hv
  unfold eligList at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact cond_lt2 _

/-- the eligibility mask has at most 10 bits -/
theorem eligMask_lt (I : Inst) (X Y : ℕ) : eligMask I X Y < 2 ^ 10 := by
  rw [eligMask_eq]
  cases (I.inQ && !inQ2 X Y)
  · rw [Bool.cond_false]
    have := packW_lt 1 (eligList I X Y) (eligList_bits I X Y)
    simpa [eligList] using this
  · rw [Bool.cond_true]; norm_num

theorem laneBox_mem (pts : List (ℕ × ℕ)) (p : ℕ × ℕ) (hp : p ∈ pts) :
    (laneBox pts).x0 ≤ p.1 ∧ p.1 ≤ (laneBox pts).x1 ∧ (laneBox pts).y0 ≤ p.2 ∧ p.2 ≤ (laneBox pts).y1 := by
  cases pts with
  | nil => simp at hp
  | cons a ps =>
    unfold laneBox
    -- invariant for the fold
    have key : ∀ (b : Box) (l : List (ℕ × ℕ)),
        let b' := l.foldl (fun b q => ⟨min b.x0 q.1, nmax b.x1 q.1, min b.y0 q.2, nmax b.y1 q.2⟩) b
        b'.x0 ≤ b.x0 ∧ b.x1 ≤ b'.x1 ∧ b'.y0 ≤ b.y0 ∧ b.y1 ≤ b'.y1 ∧
        ∀ r ∈ l, b'.x0 ≤ r.1 ∧ r.1 ≤ b'.x1 ∧ b'.y0 ≤ r.2 ∧ r.2 ≤ b'.y1 := by
      intro b l
      induction l generalizing b with
      | nil => simp
      | cons r l ih =>
        simp only [List.foldl_cons]
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih ⟨min b.x0 r.1, nmax b.x1 r.1, min b.y0 r.2, nmax b.y1 r.2⟩
        have m1 : ∀ a b : ℕ, a ≤ nmax a b ∧ b ≤ nmax a b := by
          intro a b; rw [nmax_eq]; exact ⟨le_max_left _ _, le_max_right _ _⟩
        simp only at h1 h2 h3 h4
        refine ⟨le_trans h1 (min_le_left _ _), le_trans (m1 _ _).1 h2, le_trans h3 (min_le_left _ _),
          le_trans (m1 _ _).1 h4, ?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨le_trans h1 (min_le_right _ _), le_trans (m1 _ _).2 h2, le_trans h3 (min_le_right _ _),
            le_trans (m1 _ _).2 h4⟩
        · exact h5 s hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := key ⟨a.1, a.1, a.2, a.2⟩ ps
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨h1, h2, h3, h4⟩
    · exact h5 p hp

theorem noFlagBox_spec (bx : ℕ × ℕ × ℕ × ℕ) (lb : Box) (h : noFlagBox bx lb = true) (X Y : ℕ)
    (hx0 : lb.x0 ≤ X) (hx1 : X ≤ lb.x1) (hy0 : lb.y0 ≤ Y) (hy1 : Y ≤ lb.y1) :
    flagT bx X Y = false := by
  unfold noFlagBox at h
  unfold flagT
  simp only [Bool.and_eq_true, Bool.or_eq_true, nbeq, nblt, nadd, decide_eq_true_eq] at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, nblt, nble, nadd, decide_eq_false_iff_not, not_lt,
    not_le]
  omega

theorem domF_spec (n m g : ℕ) (pts : List (ℕ × ℕ)) (lb : Box) (hlb : ∀ p ∈ pts, lb.x0 ≤ p.1 ∧
      p.1 ≤ lb.x1 ∧ lb.y0 ≤ p.2 ∧ p.2 ≤ lb.y1) :
    ∀ (lay : List (List (ℕ × ℕ × ℕ × ℕ))) (k0 : ℕ), domF n m g pts lb lay k0 = true →
      ∀ k < lay.length, ∀ p ∈ pts, flagT ((lay.getD k []).getD g (0, 0, 0, 0)) p.1 p.2 = true →
        m.testBit (n + (k0 + k)) = true := by
  intro lay
  induction lay with
  | nil => intro k0 _ k hk; simp at hk
  | cons L Ls ih =>
    intro k0 h k hk p hp hf
    simp only [domF, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases k with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero] at hf ⊢
      rcases h1 with h1 | h1 | h1
      · rw [← testB_eq]; simpa [nadd] using h1
      · obtain ⟨a, b, c, d⟩ := hlb p hp
        rw [noFlagBox_spec _ lb h1 p.1 p.2 a b c d] at hf; exact absurd hf (by simp)
      · rw [List.all_eq_true] at h1
        have := h1 p hp; rw [hf] at this; exact absurd this (by simp)
    | succ k =>
      have := ih (Nat.succ k0) h2 k (by simpa using hk) p hp (by simpa using hf)
      rw [show k0 + (k + 1) = Nat.succ k0 + k by omega]; exact this

theorem covOf_spec (ents : List (ℕ × ℕ × List ℕ)) (i : ℕ) (h : (covOf ents).testBit i = true) :
    ∃ en ∈ ents, ∃ l ∈ en.2.2, i = 10 * l + en.1 := by
  induction ents with
  | nil => simp [covOf] at h
  | cons en es ih =>
    simp only [covOf, nlor, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨en, List.mem_cons_self, ?_⟩
      -- the inner fold
      have key : ∀ (acc : ℕ) (ls : List ℕ), (ls.foldl (fun acc l => Nat.lor acc (Nat.shiftLeft 1
          (Nat.add (Nat.mul 10 l) en.1))) acc).testBit i = true →
          acc.testBit i = true ∨ ∃ l ∈ ls, i = 10 * l + en.1 := by
        intro acc ls
        induction ls generalizing acc with
        | nil => intro h; exact Or.inl h
        | cons l ls ihl =>
          intro h
          rcases ihl _ h with h' | ⟨l', hl', he⟩
          · simp only [nlor, nshl, nadd, nmul, Nat.testBit_lor, Bool.or_eq_true, one_mul] at h'
            rcases h' with h' | h'
            · exact Or.inl h'
            · rw [Nat.testBit_two_pow] at h'
              right; refine ⟨l, List.mem_cons_self, ?_⟩
              simp only [decide_eq_true_eq] at h'; omega
          · exact Or.inr ⟨l', List.mem_cons_of_mem _ hl', he⟩
      obtain ⟨g, c, ls⟩ := en
      rcases key 0 ls h with h0 | h0
      · simp at h0
      · exact h0
    · obtain ⟨en', h1, h2⟩ := ih h
      exact ⟨en', List.mem_cons_of_mem _ h1, h2⟩

/-- the mask property of a candidate `(X, Y)` for group `g` -/
def MaskOK (I : Inst) (n g m X Y : ℕ) : Prop :=
  (∀ j < n, d2 X Y (I.W.getD j (0, 0)).1 (I.W.getD j (0, 0)).2 ≤ RHO2 → m.testBit j = true) ∧
  (∀ k < I.lay.length, flagT ((I.lay.getD k []).getD g (0, 0, 0, 0)) X Y = true →
    m.testBit (n + k) = true)

/-- **Cell soundness.** -/
theorem cell_sound (I : Inst) (n nch : ℕ) (tabs : List MT) (q : Cell) (h : ℕ)
    (ents : List (ℕ × ℕ × List ℕ))
    (hok : cellOK I n nch tabs (packOf I.W) q h ents = true)
    (hn : I.W.length = n) (hnch : n ≤ 47 * nch) (htabs : tabs.length = 10)
    (hW : ∀ w ∈ I.W, w.1 < 2 ^ 21 ∧ w.2 < 2 ^ 21)
    (X Y : ℕ)
    (hc : (X, Y) ∈ inCellL q (cellCands (Nat.add q.x0 q.x1) (Nat.add q.y0 q.y1) (sq (Nat.add h 6))
      (I.W.filter (annulus q)) (I.XS.filter (fun a => Nat.ble q.x0 a && Nat.blt a q.x1))
      (I.YS.filter (fun b => Nat.ble q.y0 b && Nat.blt b q.y1))))
    (g : ℕ) (hg : (eligMask I X Y).testBit g = true) :
    ∃ m ∈ (tabs.getD g MT.e).leaves, MaskOK I n g m X Y := by
  unfold cellOK at hok
  simp only at hok
  set CC := cellCands (Nat.add q.x0 q.x1) (Nat.add q.y0 q.y1) (sq (Nat.add h 6))
      (I.W.filter (annulus q)) (I.XS.filter (fun a => Nat.ble q.x0 a && Nat.blt a q.x1))
      (I.YS.filter (fun b => Nat.ble q.y0 b && Nat.blt b q.y1)) with hCC
  set C := inCellL q CC with hC
  rw [packL_eq] at hok
  simp only [Nat.mul_zero, pow_zero, mul_one, zero_add, Bool.and_eq_true, nble, nbeq,
    decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hx1, hy1⟩, _hh⟩, _hns⟩, hcov⟩, hents⟩ := hok
  -- lane index of the candidate
  obtain ⟨ℓ, hℓ, hCℓ⟩ := List.getElem_of_mem hc
  have hC_cell : ∀ p ∈ C, p.1 < 2 ^ 21 ∧ p.2 < 2 ^ 21 := by
    intro p hp
    obtain ⟨_, hpc⟩ := (mem_inCellL q CC p).mp hp
    rw [inCell_spec] at hpc
    constructor <;> omega
  have hXY := hC_cell (X, Y) hc
  -- eligibility bit in the packed `e`
  have helig : ∀ v ∈ C.map (fun p => eligMask I p.1 p.2), v < 2 ^ 10 := by
    intro v hv; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv; exact eligMask_lt I _ _
  have hg10 : g < 10 := by
    by_contra hge; push Not at hge
    have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (eligMask_lt I X Y)
      (Nat.pow_le_pow_right (by norm_num) hge))
    rw [hg] at this; exact absurd this (by simp)
  have he : (packW 10 (C.map fun p => eligMask I p.1 p.2)).testBit (10 * ℓ + g) = true := by
    rw [testBit_packW 10 _ helig ℓ g hg10, List.getD_eq_getElem _ _ (by simpa using hℓ)]
    simp only [List.getElem_map, hCℓ]; exact hg
  -- coverage
  have hcov' : (covOf ents).testBit (10 * ℓ + g) = true := by
    have := congrArg (fun x => Nat.testBit x (10 * ℓ + g)) hcov
    rw [nland, Nat.testBit_land, he, Bool.true_and] at this
    exact this
  obtain ⟨⟨g', c, ls⟩, hen, l, hl, hidx⟩ := covOf_spec ents _ hcov'
  have hentry := hents _ hen
  unfold entryOK at hentry
  simp only at hentry hidx
  -- the group of the entry is < 10
  cases hget : (tabs.getD g' MT.e).get c with
  | none => rw [hget] at hentry; exact absurd hentry (by simp)
  | some m =>
    rw [hget] at hentry
    have hg'10 : g' < 10 := by
      by_contra hge; push Not at hge
      rw [List.getD_eq_default _ _ (by omega), MT.get_e] at hget; exact absurd hget (by simp)
    have hlℓ : l = ℓ := by omega
    have hgg : g' = g := by omega
    subst hlℓ hgg
    refine ⟨m, MT.get_mem _ _ _ hget, ?_, ?_⟩
    · -- witnesses
      simp only [Bool.and_eq_true] at hentry
      obtain ⟨hlanes, _⟩ := hentry
      rw [fz_eq] at hlanes
      -- the lane of our candidate
      have hpts : (lane24 (packW 24 (C.map Prod.fst)) l, lane24 (packW 24 (C.map Prod.snd)) l) ∈
          ls.map fun l => (lane24 (packW 24 (C.map Prod.fst)) l, lane24 (packW 24 (C.map Prod.snd)) l) :=
        List.mem_map.mpr ⟨l, hl, rfl⟩
      have hb24 : ∀ (f : ℕ × ℕ → ℕ), (∀ p ∈ C, f p < 2 ^ 21) → ∀ v ∈ C.map f, v < 2 ^ 24 := by
        intro f hf v hv; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
        exact lt_of_lt_of_le (hf p hp) (by norm_num)
      have hX : lane24 (packW 24 (C.map Prod.fst)) l = X := by
        unfold lane24
        rw [nmod, nshr, nmul, ← Nat.shiftRight_eq_div_pow, show (16777216 : ℕ) = 2 ^ 24 by norm_num,
          packW_extract 24 _ (hb24 Prod.fst (fun p hp => (hC_cell p hp).1)) l,
          List.getD_eq_getElem _ _ (by simpa using hℓ)]
        simp [hCℓ]
      have hY : lane24 (packW 24 (C.map Prod.snd)) l = Y := by
        unfold lane24
        rw [nmod, nshr, nmul, ← Nat.shiftRight_eq_div_pow, show (16777216 : ℕ) = 2 ^ 24 by norm_num,
          packW_extract 24 _ (hb24 Prod.snd (fun p hp => (hC_cell p hp).2)) l,
          List.getD_eq_getElem _ _ (by simpa using hℓ)]
        simp [hCℓ]
      rw [hX, hY] at hpts
      -- lanesIn over the points
      have lanes_spec : ∀ (pts : List (ℕ × ℕ)), lanesIn (packOf I.W) (spread m nch) pts = true →
          ∀ p ∈ pts, Nat.land (nearBits (packOf I.W) p.1 p.2) (spread m nch) =
            nearBits (packOf I.W) p.1 p.2 := by
        intro pts
        induction pts with
        | nil => intro _ p hp; simp at hp
        | cons a ps ih =>
          intro h p hp
          simp only [lanesIn, Bool.and_eq_true, fz_eq, nbeq, decide_eq_true_eq] at h
          rcases List.mem_cons.mp hp with rfl | hp
          · exact h.1
          · exact ih h.2 p hp
      have hland := lanes_spec _ hlanes (X, Y) hpts
      intro j hj hd
      have hbit := testBit_nearBits I.W hW X Y hXY.1 hXY.2 j (by omega)
      simp only at hland
      have h1 : (nearBits (packOf I.W) X Y).testBit (48 * j + 47) = true := by rw [hbit]; simpa using hd
      have h2 := congrArg (fun x => Nat.testBit x (48 * j + 47)) hland
      simp only [nland, Nat.testBit_land, h1] at h2
      rw [testBit_spread m nch j (by omega)] at h2
      exact h2
    · -- flags
      simp only [Bool.and_eq_true] at hentry
      obtain ⟨_, hflags⟩ := hentry
      intro k hk hf
      have hp : (X, Y) ∈ ls.map fun l => (lane24 (packW 24 (C.map Prod.fst)) l,
          lane24 (packW 24 (C.map Prod.snd)) l) := by
        have hb24 : ∀ (f : ℕ × ℕ → ℕ), (∀ p ∈ C, f p < 2 ^ 21) → ∀ v ∈ C.map f, v < 2 ^ 24 := by
          intro f hf v hv; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
          exact lt_of_lt_of_le (hf p hp) (by norm_num)
        refine List.mem_map.mpr ⟨l, hl, ?_⟩
        unfold lane24
        simp only [nmod, nshr, nmul, ← Nat.shiftRight_eq_div_pow, show (16777216 : ℕ) = 2 ^ 24 by norm_num]
        rw [packW_extract 24 _ (hb24 Prod.fst (fun p hp => (hC_cell p hp).1)) l,
          packW_extract 24 _ (hb24 Prod.snd (fun p hp => (hC_cell p hp).2)) l,
          List.getD_eq_getElem _ _ (by simpa using hℓ), List.getD_eq_getElem _ _ (by simpa using hℓ)]
        simp [hCℓ]
      have := domF_spec n m g' _ _ (laneBox_mem _) I.lay 0 hflags k hk (X, Y) hp hf
      simpa using this

end P10Cert
