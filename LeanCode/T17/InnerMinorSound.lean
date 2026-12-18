import T17.InnerMinor

noncomputable section
namespace T17.Inner.Minor
open K CAP.UniPos CAP.Enum

theorem endpoints (a b l u : ℕ)
    (ha : 0 < a)
    (hl : a*a*10^9 + 2*u*2^120 ≤ 4*10^9*2^120)
    (hu : 4*10^9*2^120 ≤ b*b*10^9 + 2*l*2^120) (t : ℝ)
    (ht : t ∈ Set.Icc ((l:ℝ)/10^9 - 1) ((u:ℝ)/10^9 - 1)) :
    0 < Real.sqrt (2 - 2*t) ∧
    (a:ℝ) / 2^60 ≤ Real.sqrt (2 - 2*t) ∧ Real.sqrt (2 - 2*t) ≤ (b:ℝ) / 2^60 := by
  have ha' : 0 < (a:ℝ) / 2^60 := by positivity
  have hl' : (a:ℝ)*a*10^9 + 2*u*2^120 ≤ 4*10^9*2^120 := by exact_mod_cast hl
  have hu' : 4*10^9*2^120 ≤ (b:ℝ)*b*10^9 + 2*l*2^120 := by exact_mod_cast hu
  have hal : (a:ℝ)/2^60 ≤ Real.sqrt (2 - 2*t) := Real.le_sqrt_of_sq_le
    (by linarith only [ht.2, hl'])
  exact ⟨ha'.trans_le hal, hal,
    (Real.sqrt_le_sqrt (by linarith only [ht.1, hu'] : 2-2*t ≤ ((b:ℝ)/2^60)^2)).trans_eq
      (Real.sqrt_sq (by positivity))⟩

theorem chord_sign {i j : I} (hn : i < j) (u : ℝ) (hu : u ∈ Set.Icc (lo i j) (hi i j)) :
    0 < (read i j).scale ∧ 0 < Real.sqrt (2 - 2*u) ∧
    0 ≤ pEvalG par (read i j).coeff (Real.sqrt (2 - 2*u)) := by
  have h := Labels.allPairs_sound chord_ok i j
  simp only [chordCheck, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Nat.blt_eq,
    Nat.ble_eq, not_le.mpr (show i.val < j.val from hn), false_or] at h
  have hm : read i j ∈ rows := by
    simp only [read, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.1.1.1.1, Option.getD_some,
      List.getElem_mem]
  have ht := endpoints _ _ _ _ h.1.1.2 h.1.2 h.2 u hu
  exact ⟨h.1.1.1.2, ht.1,
    (checkPoly_sound par (read i j).coeff (read i j).start (read i j).cuts
      ((allList_iff _ _).mp sign_ok _ hm) _
      (by simpa only [par, Nat.cast_zero, sub_zero] using ht.2.1)
      (by simpa only [par, Nat.cast_zero, sub_zero] using ht.2.2)).1⟩

theorem sound {i j : I} (hn : i < j) (he : matchesRow i j = true) :
    Raw.i180.PairValid i j := by
  intro u hu
  obtain ⟨hs, hr, hx⟩ := chord_sign hn u hu
  have hid := zero_sound (a:=identity i j) pack_good he (Real.sqrt (2-2*u)) 0 0
  simp only [identity, val_sub, val_mul, val_nat, val_X0, coeff_val, liability_val hn,
    val_divide _ _ (by decide : 0 < 2), Nat.cast_one, Nat.cast_ofNat,
    Real.mul_self_sqrt (Real.sqrt_pos.mp hr).le] at hid
  rw [show 1 - (2 - 2 * u) / 2 = u by ring] at hid
  have hm := nonneg_of_mul_nonneg_right (hx.trans_eq (sub_eq_zero.mp hid))
    (Nat.cast_pos.mpr hs)
  linarith only [(mul_le_mul_iff_right₀ hr).mp
    ((sub_nonneg.mp hm).trans_eq (mul_inv_cancel₀ hr.ne').symm)]

end T17.Inner.Minor

