/-!
# All 18 neighborhoods
-/

namespace P10Optimality

open P10Cert

theorem layZ_get0 (g : ℕ) (hg : g < 10) :
    (layZ.getD 0 []).getD g (0, 0, 0, 0) = hboxZ 29999 29999 44999 g := by
  interval_cases g <;> decide

theorem layZ_get1 (g : ℕ) (hg : g < 10) :
    (layZ.getD 1 []).getD g (0, 0, 0, 0) = vboxZ 29999 29999 44999 g := by
  interval_cases g <;> decide

theorem layZ_get2 (g : ℕ) (hg : g < 10) :
    (layZ.getD 2 []).getD g (0, 0, 0, 0) = hboxZ 19999 29999 57999 g := by
  interval_cases g <;> decide

theorem layZ_get3 (g : ℕ) (hg : g < 10) :
    (layZ.getD 3 []).getD g (0, 0, 0, 0) = vboxZ 19999 29999 57999 g := by
  interval_cases g <;> decide

theorem layZ_get4 (g : ℕ) (hg : g < 10) :
    (layZ.getD 4 []).getD g (0, 0, 0, 0) = hboxZ 14999 19999 74999 g := by
  interval_cases g <;> decide

theorem layZ_get5 (g : ℕ) (hg : g < 10) :
    (layZ.getD 5 []).getD g (0, 0, 0, 0) = vboxZ 14999 19999 74999 g := by
  interval_cases g <;> decide

theorem layZ_get6 (g : ℕ) (hg : g < 10) :
    (layZ.getD 6 []).getD g (0, 0, 0, 0) = hboxZ 19999 44999 39999 g := by
  interval_cases g <;> decide

theorem layZ_get7 (g : ℕ) (hg : g < 10) :
    (layZ.getD 7 []).getD g (0, 0, 0, 0) = vboxZ 19999 44999 39999 g := by
  interval_cases g <;> decide

theorem layZ_get8 (g : ℕ) (hg : g < 10) :
    (layZ.getD 8 []).getD g (0, 0, 0, 0) = hboxZ 39999 19999 42999 g := by
  interval_cases g <;> decide

theorem layZ_get9 (g : ℕ) (hg : g < 10) :
    (layZ.getD 9 []).getD g (0, 0, 0, 0) = vboxZ 39999 19999 42999 g := by
  interval_cases g <;> decide

theorem layZ_get10 (g : ℕ) (hg : g < 10) :
    (layZ.getD 10 []).getD g (0, 0, 0, 0) = hboxZ 44999 14999 44999 g := by
  interval_cases g <;> decide

theorem layZ_get11 (g : ℕ) (hg : g < 10) :
    (layZ.getD 11 []).getD g (0, 0, 0, 0) = vboxZ 44999 14999 44999 g := by
  interval_cases g <;> decide

theorem layZ_get12 (g : ℕ) (hg : g < 10) :
    (layZ.getD 12 []).getD g (0, 0, 0, 0) = hboxZ 9999 34999 64999 g := by
  interval_cases g <;> decide

theorem layZ_get13 (g : ℕ) (hg : g < 10) :
    (layZ.getD 13 []).getD g (0, 0, 0, 0) = vboxZ 9999 34999 64999 g := by
  interval_cases g <;> decide

theorem layZ_get14 (g : ℕ) (hg : g < 10) :
    (layZ.getD 14 []).getD g (0, 0, 0, 0) = hboxZ 24999 29999 51999 g := by
  interval_cases g <;> decide

theorem layZ_get15 (g : ℕ) (hg : g < 10) :
    (layZ.getD 15 []).getD g (0, 0, 0, 0) = vboxZ 24999 29999 51999 g := by
  interval_cases g <;> decide

theorem layZ_get16 (g : ℕ) (hg : g < 10) :
    (layZ.getD 16 []).getD g (0, 0, 0, 0) = hboxZ 34999 34999 29999 g := by
  interval_cases g <;> decide

theorem layZ_get17 (g : ℕ) (hg : g < 10) :
    (layZ.getD 17 []).getD g (0, 0, 0, 0) = vboxZ 34999 34999 29999 g := by
  interval_cases g <;> decide

/-- **Neighborhood bound.**  A labeled cover lying in one of the 18 product neighborhoods has
radius at least `rStar`. -/
theorem nbhd_bound (s : ℝ) (d : ℕ → Point) (hL : LCover s d) (k : ℕ) (hk : k < 18)
    (hin : ∀ g < 10, inBoxR ((layZ.getD k []).getD g (0, 0, 0, 0)) (d g)) : rStar ≤ s := by
  interval_cases k
  · exact profile_box_H s d hL 29999 29999 44999 (fun g hg => by have := hin g hg; rwa [layZ_get0 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_V s d hL 29999 29999 44999 (fun g hg => by have := hin g hg; rwa [layZ_get1 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_H s d hL 19999 29999 57999 (fun g hg => by have := hin g hg; rwa [layZ_get2 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_V s d hL 19999 29999 57999 (fun g hg => by have := hin g hg; rwa [layZ_get3 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_H s d hL 14999 19999 74999 (fun g hg => by have := hin g hg; rwa [layZ_get4 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_V s d hL 14999 19999 74999 (fun g hg => by have := hin g hg; rwa [layZ_get5 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_H s d hL 19999 44999 39999 (fun g hg => by have := hin g hg; rwa [layZ_get6 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_V s d hL 19999 44999 39999 (fun g hg => by have := hin g hg; rwa [layZ_get7 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_H s d hL 39999 19999 42999 (fun g hg => by have := hin g hg; rwa [layZ_get8 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_V s d hL 39999 19999 42999 (fun g hg => by have := hin g hg; rwa [layZ_get9 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_H s d hL 44999 14999 44999 (fun g hg => by have := hin g hg; rwa [layZ_get10 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_V s d hL 44999 14999 44999 (fun g hg => by have := hin g hg; rwa [layZ_get11 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_H s d hL 9999 34999 64999 (fun g hg => by have := hin g hg; rwa [layZ_get12 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_V s d hL 9999 34999 64999 (fun g hg => by have := hin g hg; rwa [layZ_get13 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_H s d hL 24999 29999 51999 (fun g hg => by have := hin g hg; rwa [layZ_get14 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_V s d hL 24999 29999 51999 (fun g hg => by have := hin g hg; rwa [layZ_get15 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_H s d hL 34999 34999 29999 (fun g hg => by have := hin g hg; rwa [layZ_get16 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)
  · exact profile_box_V s d hL 34999 34999 29999 (fun g hg => by have := hin g hg; rwa [layZ_get17 g hg] at this)
      (by norm_num) (by norm_num) (by norm_num)

end P10Optimality
