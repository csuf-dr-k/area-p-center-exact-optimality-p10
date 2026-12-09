/-!
# The 18 product neighborhoods (formula, shared by the analytic lemma and the complement certificate)

Raw integer bounds are in units of `10^-6`; the horizontal layout of profile `(o, t, m)` gives group
`3 i + j` the box `[u - m, u + m] × [0, 10^6]` (`j = 1`, `u = 0, 666667, 10^6`) or
`[u - o, u + o] × [v - t, v + t]` (`j ≠ 1`, `u = 166667, 500000, 833333`, `v = 140883` or `859117`),
and the extra group 9 the box `[333333 - m, 333333 + m] × [0, 10^6]`; the vertical layout is the
transpose with the anchor relabeling `3 i + j ↦ 3 j + i`.  Layout order: `H1, V1, H2, V2, …, H9, V9`.
-/

namespace P10Cert

def PROFS : List (ℕ × ℕ × ℕ) :=
  [(29999, 29999, 44999), (19999, 29999, 57999), (14999, 19999, 74999),
   (19999, 44999, 39999), (39999, 19999, 42999), (44999, 14999, 44999),
   (9999, 34999, 64999), (24999, 29999, 51999), (34999, 34999, 29999)]

/-- raw horizontal box of group `g` for profile `(o, t, m)` -/
def hboxZ (o t m g : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  if g = 9 then (333333 - (m : ℤ), 333333 + (m : ℤ), 0, 1000000)
  else if g % 3 = 1 then
    ([0, 666667, 1000000].getD (g / 3) 0 - (m : ℤ), [0, 666667, 1000000].getD (g / 3) 0 + (m : ℤ), 0, 1000000)
  else
    ([166667, 500000, 833333].getD (g / 3) 0 - (o : ℤ), [166667, 500000, 833333].getD (g / 3) 0 + (o : ℤ),
     (if g % 3 = 0 then 140883 else 859117) - (t : ℤ), (if g % 3 = 0 then 140883 else 859117) + (t : ℤ))

/-- anchor relabeling under transposition -/
def tauT (g : ℕ) : ℕ := if g < 9 then 3 * (g % 3) + g / 3 else g

/-- raw vertical box: transpose of the horizontal box of the transposed group -/
def vboxZ (o t m g : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  ((hboxZ o t m (tauT g)).2.2.1, (hboxZ o t m (tauT g)).2.2.2, (hboxZ o t m (tauT g)).1,
   (hboxZ o t m (tauT g)).2.1)

def layZ : List (List (ℤ × ℤ × ℤ × ℤ)) :=
  PROFS.flatMap fun p => [(List.range 10).map (hboxZ p.1 p.2.1 p.2.2), (List.range 10).map (vboxZ p.1 p.2.1 p.2.2)]

/-- active bound in offset coordinates (`0` = inactive: outside `(0, 10^6)`) -/
def actv (b : ℤ) : ℕ := if 0 < b ∧ b < 1000000 then (b + 524288).toNat else 0

def actBox (b : ℤ × ℤ × ℤ × ℤ) : ℕ × ℕ × ℕ × ℕ := (actv b.1, actv b.2.1, actv b.2.2.1, actv b.2.2.2)

/-- the layouts of the complement certificate -/
def layN : List (List (ℕ × ℕ × ℕ × ℕ)) := layZ.map (List.map actBox)

end P10Cert
