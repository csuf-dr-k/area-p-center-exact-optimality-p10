/-!
# Stage F (soundness, part 1): packed lanes, SWAR distance tests, mask spreading
-/

namespace P10Cert

/-! ## Normalisation of kernel primitives to operator notation -/

theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem nshl (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
theorem nshr (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
theorem nland (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem nlor (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem nxor (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem nble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
theorem nblt (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
theorem nbeq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

/-! ## Generic little-endian packing -/

/-- `packW w [v₀, v₁, …] = v₀ + 2^w v₁ + 2^(2w) v₂ + …` -/
def packW (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs => v + 2 ^ w * packW w vs

theorem testBit_packW (w : ℕ) (vs : List ℕ) (hb : ∀ v ∈ vs, v < 2 ^ w) (j r : ℕ) (hr : r < w) :
    (packW w vs).testBit (w * j + r) = (vs.getD j 0).testBit r := by
  induction vs generalizing j with
  | nil => simp [packW]
  | cons v vs ih =>
    simp only [packW]
    rw [add_comm, Nat.testBit_two_pow_mul_add _ (hb v List.mem_cons_self)]
    cases j with
    | zero => simp [hr]
    | succ j =>
      have h1 : ¬ (w * (j + 1) + r < w) := by nlinarith
      simp only [h1, ↓reduceIte]
      have e : w * (j + 1) + r - w = w * j + r := by
        rw [Nat.mul_succ]; omega
      rw [e, ih (fun v hv => hb v (List.mem_cons_of_mem _ hv)) j]
      simp

theorem packW_lt (w : ℕ) (l : List ℕ) (hb : ∀ v ∈ l, v < 2 ^ w) : packW w l < 2 ^ (w * l.length) := by
  induction l with
  | nil => simp [packW]
  | cons v l ih =>
    simp only [packW, List.length_cons]
    have h1 := hb v List.mem_cons_self
    have h2 := ih (fun u hu => hb u (List.mem_cons_of_mem _ hu))
    have : 2 ^ (w * (l.length + 1)) = 2 ^ w * 2 ^ (w * l.length) := by rw [← pow_add]; ring_nf
    rw [this]
    have h3 : packW w l + 1 ≤ 2 ^ (w * l.length) := h2
    calc v + 2 ^ w * packW w l < 2 ^ w + 2 ^ w * packW w l := by omega
      _ = 2 ^ w * (packW w l + 1) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * l.length) := Nat.mul_le_mul_left _ h3

/-- every position `i` decomposes as `w * (i / w) + i % w` -/
theorem testBit_packW' (w : ℕ) (hw : 0 < w) (vs : List ℕ) (hb : ∀ v ∈ vs, v < 2 ^ w) (i : ℕ) :
    (packW w vs).testBit i = (vs.getD (i / w) 0).testBit (i % w) := by
  have := testBit_packW w vs hb (i / w) (i % w) (Nat.mod_lt _ hw)
  rwa [Nat.div_add_mod] at this

theorem packW_extract (w : ℕ) (vs : List ℕ) (hb : ∀ v ∈ vs, v < 2 ^ w) (j : ℕ) :
    (packW w vs >>> (w * j)) % 2 ^ w = vs.getD j 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and]
    rw [show i + w * j = w * j + i by ring, testBit_packW w vs hb j i hi]
  · simp only [hi, decide_false, Bool.false_and]
    have hlt : vs.getD j 0 < 2 ^ i := by
      have : vs.getD j 0 < 2 ^ w := by
        rcases Nat.lt_or_ge j vs.length with hj | hj
        · rw [List.getD_eq_getElem _ _ hj]; exact hb _ (List.getElem_mem hj)
        · rw [List.getD_eq_default _ _ hj]; positivity
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi))
    exact (Nat.testBit_eq_false_of_lt hlt).symm

/-! ## The packing accumulator of `packL` -/

theorem packL_eq (I : Inst) (ps : List (ℕ × ℕ)) (k px py e : ℕ) :
    packL I ps k (px, py, e) =
      (px + packW 24 (ps.map Prod.fst) * 2 ^ (24 * k),
       py + packW 24 (ps.map Prod.snd) * 2 ^ (24 * k),
       e + packW 10 (ps.map fun p => eligMask I p.1 p.2) * 2 ^ (10 * k)) := by
  induction ps generalizing k px py e with
  | nil => simp [packL, packW]
  | cons p ps ih =>
    simp only [packL, List.map_cons, packW]
    rw [ih]
    simp only [nadd, nmul, nshl, Nat.succ_eq_add_one]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-! ## SWAR distance test -/

/-- the packed witness structure built from a witness list -/
def packOf (W : List (ℕ × ℕ)) : WPack :=
  ⟨packW 48 (W.map Prod.fst), packW 48 (W.map Prod.snd),
   packW 48 (W.map fun w => w.1 * w.1 + w.2 * w.2),
   packW 48 (W.map fun _ => 1), packW 48 (W.map fun _ => 2 ^ 47)⟩

theorem adiff_int (a b : ℕ) : ((adiff a b : ℕ) : ℤ) = |(a : ℤ) - b| := by
  unfold adiff
  simp only [nadd, nsub]
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, abs_of_nonpos (by omega)]; push_cast [h]; ring
  · rw [Nat.sub_eq_zero_of_le h, abs_of_nonneg (by omega)]; push_cast [h]; ring

theorem adiff_sq_int (a b : ℕ) : ((sq (adiff a b) : ℕ) : ℤ) = ((a : ℤ) - b) ^ 2 := by
  unfold sq; simp only [nmul]; push_cast; rw [adiff_int, ← pow_two, sq_abs]

theorem d2_int (x y u v : ℕ) : ((d2 x y u v : ℕ) : ℤ) = ((x : ℤ) - u) ^ 2 + ((y : ℤ) - v) ^ 2 := by
  unfold d2; simp only [nadd]; push_cast; rw [adiff_sq_int, adiff_sq_int]

/-- The packed affine combination computed by `nearBits` equals the packing of the biased
squared distances. -/
theorem swar_identity (W : List (ℕ × ℕ)) (X Y : ℕ) :
    let P := packOf W
    2 * X * P.WX + 2 * Y * P.WY ≤ P.WS + (X * X + Y * Y + BIAS) * P.ONES ∧
    P.WS + (X * X + Y * Y + BIAS) * P.ONES - (2 * X * P.WX + 2 * Y * P.WY) =
      packW 48 (W.map fun w => d2 X Y w.1 w.2 + BIAS) := by
  intro P
  have key : ((P.WS + (X * X + Y * Y + BIAS) * P.ONES : ℕ) : ℤ) =
      ((2 * X * P.WX + 2 * Y * P.WY : ℕ) : ℤ) +
        ((packW 48 (W.map fun w => d2 X Y w.1 w.2 + BIAS) : ℕ) : ℤ) := by
    simp only [P, packOf]
    induction W with
    | nil => simp [packW]
    | cons w W ih =>
      simp only [List.map_cons, packW]
      push_cast at ih ⊢
      rw [d2_int]
      linear_combination (2 : ℤ) ^ 48 * ih
  constructor
  · exact_mod_cast (show ((2 * X * P.WX + 2 * Y * P.WY : ℕ) : ℤ) ≤
      ((P.WS + (X * X + Y * Y + BIAS) * P.ONES : ℕ) : ℤ) by rw [key]; simp)
  · have := key
    omega

theorem BIAS_eq : BIAS + RHO2 + 1 = 2 ^ 47 := by unfold BIAS RHO2; norm_num

/-- **SWAR near test.**  Bits of `nearBits` are exactly the positions `48 j + 47` of witnesses
`j` within `RR + 3` of `(X, Y)`, provided all coordinates are below `2^21`. -/
theorem testBit_nearBits (W : List (ℕ × ℕ)) (hW : ∀ w ∈ W, w.1 < 2 ^ 21 ∧ w.2 < 2 ^ 21)
    (X Y : ℕ) (hX : X < 2 ^ 21) (hY : Y < 2 ^ 21) (j : ℕ) (hj : j < W.length) :
    (nearBits (packOf W) X Y).testBit (48 * j + 47) =
      decide (d2 X Y (W.getD j (0, 0)).1 (W.getD j (0, 0)).2 ≤ RHO2) := by
  obtain ⟨_, hid⟩ := swar_identity W X Y
  unfold nearBits sq
  simp only [nadd, nsub, nmul, nland, nxor] at hid ⊢
  rw [hid]
  have hd2 : ∀ w ∈ W, d2 X Y w.1 w.2 + BIAS < 2 ^ 48 := by
    intro w hw
    obtain ⟨h1, h2⟩ := hW w hw
    have : (d2 X Y w.1 w.2 : ℤ) ≤ 2 * (2 ^ 21) ^ 2 := by
      rw [d2_int]; nlinarith
    have hb := BIAS_eq
    unfold RHO2 at hb
    omega
  have hbm : ∀ v ∈ W.map (fun w => d2 X Y w.1 w.2 + BIAS), v < 2 ^ 48 := by
    intro v hv; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv; exact hd2 w hw
  have hbH : ∀ v ∈ W.map (fun (_ : ℕ × ℕ) => (2 : ℕ) ^ 47), v < 2 ^ 48 := by
    intro v hv; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv; norm_num
  rw [Nat.testBit_xor, Nat.testBit_land]
  simp only [packOf]
  rw [testBit_packW 48 _ hbH j 47 (by norm_num), testBit_packW 48 _ hbm j 47 (by norm_num)]
  have hjm : j < (W.map fun (_ : ℕ × ℕ) => (2 : ℕ) ^ 47).length := by simpa using hj
  rw [List.getD_eq_getElem _ _ hjm, List.getD_eq_getElem _ _ (by simpa using hj),
      List.getD_eq_getElem _ _ hj]
  simp only [List.getElem_map]
  have h47 : (2 ^ 47 : ℕ).testBit 47 = true := by rw [Nat.testBit_two_pow]; rfl
  rw [h47]
  set dd := d2 X Y W[j].1 W[j].2
  have hlt := hd2 W[j] (List.getElem_mem hj)
  have hb := BIAS_eq
  have hlt' : dd + BIAS < 281474976710656 := by
    have : (2 : ℕ) ^ 48 = 281474976710656 := by norm_num
    rw [this] at hlt; exact hlt
  have hb' : BIAS + RHO2 + 1 = 140737488355328 := by
    rw [hb]; norm_num
  have ht : (dd + BIAS).testBit 47 = decide (dd + BIAS ≥ 140737488355328) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have e : (2 : ℕ) ^ 47 = 140737488355328 := by norm_num
    rw [e]
    by_cases h : dd + BIAS ≥ 140737488355328
    · rw [decide_eq_true h]; apply decide_eq_true; omega
    · rw [decide_eq_false h]; apply decide_eq_false; omega
  rw [ht]
  by_cases h : dd ≤ RHO2
  · rw [decide_eq_false (by omega : ¬ (dd + BIAS ≥ 140737488355328)), decide_eq_true h]; rfl
  · rw [decide_eq_true (by omega : dd + BIAS ≥ 140737488355328), decide_eq_false h]; rfl

/-- `nearBits` has no bits outside the witness positions. -/
theorem testBit_nearBits_other (W : List (ℕ × ℕ)) (X Y i : ℕ)
    (hi : ∀ j < W.length, i ≠ 48 * j + 47) : (nearBits (packOf W) X Y).testBit i = false := by
  unfold nearBits
  simp only [nxor, nland]
  have hbH : ∀ v ∈ W.map (fun (_ : ℕ × ℕ) => (2 : ℕ) ^ 47), v < 2 ^ 48 := by
    intro v hv; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv; norm_num
  have hHI : (packOf W).HI.testBit i = false := by
    simp only [packOf]
    rw [testBit_packW' 48 (by norm_num) _ hbH i]
    rcases Nat.lt_or_ge (i / 48) W.length with hj | hj
    · rw [List.getD_eq_getElem _ _ (by simpa using hj)]
      simp only [List.getElem_map]
      have hne : i % 48 ≠ 47 := by
        intro h; apply hi (i / 48) hj; have := Nat.div_add_mod i 48; omega
      rw [Nat.testBit_two_pow]; simp [Ne.symm hne]
    · rw [List.getD_eq_default _ _ (by simpa using hj)]; simp
  rw [Nat.testBit_xor, Nat.testBit_land, hHI]; simp

/-! ## Mask spreading -/

theorem SPMAG_eq : SPMAG = packW 47 (List.replicate 47 1) := by
  unfold SPMAG; decide

theorem SPPAT_eq : SPPAT = packW 48 (List.replicate 47 1) := by
  unfold SPPAT; decide

theorem packW_mul (w : ℕ) (vs : List ℕ) (x : ℕ) : x * packW w vs = packW w (vs.map (x * ·)) := by
  induction vs with
  | nil => simp [packW]
  | cons v vs ih => simp only [packW, List.map_cons]; rw [← ih]; ring

theorem testBit_spmag (x : ℕ) (hx : x < 2 ^ 47) (u t : ℕ) (hu : u < 47) (ht : t < 47) :
    (x * SPMAG).testBit (47 * u + t) = x.testBit t := by
  rw [SPMAG_eq, packW_mul, testBit_packW 47 _ _ u t ht]
  · rw [List.getD_eq_getElem _ _ (by simpa using hu)]
    simp only [List.getElem_map, List.getElem_replicate, mul_one]
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    rw [(List.mem_replicate.mp ha).2, mul_one]; exact hx

theorem testBit_one' (i : ℕ) : (1 : ℕ).testBit i = decide (i = 0) := by
  rw [show (1 : ℕ) = 2 ^ 0 by norm_num, Nat.testBit_two_pow]
  exact decide_eq_decide.mpr (by omega)

theorem testBit_SPPAT (i : ℕ) : SPPAT.testBit i = decide (i % 48 = 0 ∧ i / 48 < 47) := by
  rw [SPPAT_eq, testBit_packW' 48 (by norm_num) _ (by intro v hv; rw [(List.mem_replicate.mp hv).2]; norm_num) i]
  rcases Nat.lt_or_ge (i / 48) 47 with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp only [List.getElem_replicate, testBit_one']
    exact decide_eq_decide.mpr (by simp [h])
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    simp only [Nat.zero_testBit]
    symm; simp; omega

/-- one spread chunk: bit `48 t` is bit `t` of `x`, all other bits vanish -/
theorem testBit_chunk (x : ℕ) (hx : x < 2 ^ 47) (i : ℕ) :
    ((x * SPMAG) &&& SPPAT).testBit i = (decide (i % 48 = 0 ∧ i / 48 < 47) && x.testBit (i / 48)) := by
  rw [Nat.testBit_land, testBit_SPPAT]
  by_cases h : i % 48 = 0 ∧ i / 48 < 47
  · obtain ⟨h0, h1⟩ := h
    have e : i = 47 * (i / 48) + i / 48 := by have := Nat.div_add_mod i 48; omega
    have := testBit_spmag x hx (i / 48) (i / 48) h1 h1
    rw [← e] at this
    rw [this]; simp [h0, h1]
  · simp [h]

theorem SPPAT_lt : SPPAT < 2 ^ 2209 := by decide +kernel

set_option exponentiation.threshold 3000 in
theorem spread_lt (m k : ℕ) : spread m k < 2 ^ (2256 * k) := by
  induction k with
  | zero => simp [spread]
  | succ k ihk =>
    simp only [spread, nlor, nshl, nland, nmul, nadd, nshr]
    apply Nat.or_lt_two_pow
    · have hc : (m / 2 ^ (47 * k) &&& 140737488355327) * SPMAG &&& SPPAT < 2 ^ 2209 := by
        exact lt_of_le_of_lt Nat.and_le_right SPPAT_lt
      calc _ < 2 ^ 2209 * 2 ^ (2256 * k + 47) := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 2 ^ (2256 * (k + 1)) := by rw [← pow_add]; ring_nf
    · exact lt_of_lt_of_le ihk (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem testBit_spread (m nch j : ℕ) (hj : j < 47 * nch) :
    (spread m nch).testBit (48 * j + 47) = m.testBit j := by
  induction nch with
  | zero => omega
  | succ k ih =>
    have hsp := spread_lt m k
    simp only [spread, nlor, nshl, nland, nmul, nadd, nshr]
    rw [Nat.testBit_lor]
    have hx : m / 2 ^ (47 * k) &&& 140737488355327 < 2 ^ 47 := by
      rw [show (140737488355327 : ℕ) = 2 ^ 47 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by positivity)
    rw [show ((m / 2 ^ (47 * k) &&& 140737488355327) * SPMAG &&& SPPAT) * 2 ^ (2256 * k + 47) =
        ((m / 2 ^ (47 * k) &&& 140737488355327) * SPMAG &&& SPPAT) <<< (2256 * k + 47) from
        (Nat.shiftLeft_eq _ _).symm, Nat.testBit_shiftLeft]
    rcases Nat.lt_or_ge j (47 * k) with hjk | hjk
    · rw [ih hjk]
      have : ¬ (48 * j + 47 ≥ 2256 * k + 47) := by omega
      simp [this]
    · obtain ⟨t, rfl⟩ : ∃ t, j = 47 * k + t := ⟨j - 47 * k, by omega⟩
      have ht : t < 47 := by omega
      have hge : 48 * (47 * k + t) + 47 ≥ 2256 * k + 47 := by omega
      have hsub : 48 * (47 * k + t) + 47 - (2256 * k + 47) = 48 * t := by omega
      rw [hsub, testBit_chunk _ hx]
      have hlow : (spread m k).testBit (48 * (47 * k + t) + 47) = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hsp (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hlow]
      have e1 : 48 * t % 48 = 0 := by omega
      have e2 : 48 * t / 48 = t := by omega
      simp only [hge, decide_true, Bool.true_and, e1, e2, ht, and_self, Bool.or_false]
      rw [show (140737488355327 : ℕ) = 2 ^ 47 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
        Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      simp [ht, add_comm]

end P10Cert
