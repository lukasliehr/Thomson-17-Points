import T17.ExteriorMinor
import T17.ExteriorRadialData

/-! Evaluations in the normalized box variables. The low degree fit
representations are checked by exact univariate identities against the
chord polynomials used for the error bounds. -/

namespace T17.Exterior.Normalized
noncomputable section
open CAP.Wsos T17.Inner.K T17.Exterior.Check

variable {P : Params}

def coord (q : Fin 14) (x : ℝ) : ℝ :=
  let w := box q
  ((w.lo : ℝ) + w.hi + ((w.hi:ℝ) - w.lo) * x) / 2890000

def axis (q : Fin 14) (x : E P) : E P :=
  let w := box q
  divide (integer (w.lo + w.hi) + integer (w.hi - w.lo) * x) 2890000

theorem val_axis (q : Fin 14) (a : E P) (x y z : ℝ) :
    (axis q a).val x y z = coord q (a.val x y z) := by
  simp only [axis, val_divide _ _ (by decide : 0 < 2890000), val_mul, val_add,
    val_integer, Int.cast_add, Int.cast_sub, Nat.cast_ofNat, coord]

theorem coord_normalized (i j : I) (t : ℝ) :
    coord (orbit i j) (Raw.normalized i j t) = t :=
  have hw : 0 < ((cell i j).hi:ℝ) - (cell i j).lo := by
    exact_mod_cast (show 0 < (cell i j).hi - (cell i j).lo from widths _)
  have he : (cell i j).lower < (cell i j).upper :=
    div_lt_div_of_pos_right (sub_pos.mp hw) (by norm_num)
  have hm : Raw.normalized i j t * ((cell i j).upper - (cell i j).lower) =
      2*t - (cell i j).lower - (cell i j).upper := div_mul_cancel₀ _ (sub_pos.mpr he).ne'
  by
    simp only [coord, cell, Box.lower, Box.upper] at hm ⊢
    linarith only [hm]

theorem normalized_le {i j : I} {t : ℝ}
    (h : t ∈ Set.Icc (cell i j).lower (cell i j).upper) :
    |Raw.normalized i j t| ≤ 1 :=
  have hw : 0 < ((cell i j).hi:ℝ) - (cell i j).lo := by
    exact_mod_cast (show 0 < (cell i j).hi - (cell i j).lo from widths _)
  have he : (cell i j).lower < (cell i j).upper :=
    div_lt_div_of_pos_right (sub_pos.mp hw) (by norm_num)
  abs_le.mpr ⟨(le_div_iff₀ (sub_pos.mpr he)).mpr (by linarith only [h.1]),
    (div_le_iff₀ (sub_pos.mpr he)).mpr (by linarith only [h.2])⟩

def terms (b : Bool) : ℕ := if b then 9 else 10
def mode (p : Bool) : Mode := if p then .p else .f

def series (q : Fin 14) (b p : Bool) (a : E P) : E P :=
  divide (sum (terms b) fun d =>
    dif (CAP.slot 64 (table q b p) d) (2^63) * cheb a d) (2^52)

def seriesValue (q : Fin 14) (b p : Bool) (x : ℝ) : ℝ :=
  (∑ d : Fin (terms b), ((CAP.slot 64 (table q b p) d : ℝ) - 2^63) * tV x d.val) / 2^52

theorem val_series (q : Fin 14) (b p : Bool) (a : E P) (x y z : ℝ) :
    (series q b p a).val x y z = seriesValue q b p (a.val x y z) := by
  simp only [series, val_divide _ _ (by decide : 0 < 2^52), val_sum, val_mul,
    val_dif, val_cheb, Nat.cast_pow, Nat.cast_ofNat, seriesValue]

def compare (q : Fin 14) (b p : Bool) : E Minor.pack :=
  let a := fit q b (mode p)
  let t := axis q (X0 : E Minor.pack)
  series q b p X0 - divide
    (sum 11 fun n => integer (a.coeff n) * power (nat 2 - nat 2*t) n) a.den

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem fits_match :
    ∀ q b p, zeroTest (compare q b p) = true := by decide +kernel

theorem series_eq (i j : I) (b p : Bool) (x : ℝ) :
    seriesValue (orbit i j) b p x = radial i j b (mode p) (coord (orbit i j) x) :=
  have hz := zero_sound Minor.pack_good (fits_match (orbit i j) b p) x 0 0
  have h : (series (orbit i j) b p X0 -
      radialP i j b (mode p) (axis (orbit i j) X0) : E Minor.pack).val x 0 0 = 0 := hz
  by simpa only [val_sub, val_series, val_radialP, val_axis, val_X0, sub_eq_zero] using h

theorem series_on_box (i j : I) (b p : Bool) (u : ℝ) :
    seriesValue (orbit i j) b p (Raw.normalized i j u) = radial i j b (mode p) u :=
  (series_eq i j b p _).trans (congrArg _ (coord_normalized i j u))

def multTerm (i k j : I) (b : Bool) (x s v : E P) :=
  multP i j b s * ((v-s) * series (orbit i k) b true x +
    divide s 2 * series (orbit i k) b false x)

def mixedP (i k j : I) (x s v : E P) :=
  multTerm i k j false x s v + multTerm i k j true x s v

theorem val_mixedP (i k j : I) (a s v : E P) (x y z u : ℝ)
    (ha : a.val x y z = Raw.normalized i k u) :
    (mixedP i k j a s v).val x y z = mixAt i k j u (s.val x y z) (v.val x y z) := by
  simp only [mixedP, multTerm, val_multP, val_add, val_mul, val_divide _ _ (by decide : 0 < 2),
    Nat.cast_ofNat, val_sub, val_series, ha, series_on_box, mode, if_true,
    Bool.false_eq_true, if_false, mixAt]

end
end T17.Exterior.Normalized

