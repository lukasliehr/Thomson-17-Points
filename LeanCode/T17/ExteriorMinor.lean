
import T17.ExteriorCode
import T17.ExteriorMinorData
import CAP.UniPos.PolySound

/-! Reduction of the 136 one-variable assertions to signed polynomial
identities and checked sign intervals. -/

noncomputable section
namespace T17.Exterior.Minor
open T17.Inner.K T17.Exterior.Check CAP.UniPos CAP.Enum

/-- Twenty maximum degrees before the chord substitution (including
padded zero terms), followed by multiplication by the chord. -/
def pack : CAP.Wsos.Params := ⟨1536, 42, 1764, 72325, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem pack_good : Good pack := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  change CAP.Wsos.LayoutInj 41 42 1764
  intro a b c d e f h₁ h₂ he
  have cc : c = f := by omega
  omega

abbrev F := E pack

def read (i j : I) := rows.getD (Raw.pi i j) ⟨0,0,0,[]⟩

def chordCheck (i j : I) : Bool :=
  let r := read i j
  let b := lastCut r.start r.cuts
  let w := cell i j
  (i.val ≥ j.val) || (
    Nat.blt (Raw.pi i j) rows.length && Nat.blt 0 r.scale && Nat.blt 0 r.start &&
    decide ((r.start : ℤ)^2 * 1445000 ≤ (2890000 - 2*w.hi) * 2^120) &&
    decide ((2890000 - 2*w.lo) * 2^120 ≤ (b : ℤ)^2 * 1445000))

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem chord_ok : Labels.allPairs chordCheck = true := by decide +kernel

def coeff (r : Row) : F :=
  T17.Inner.K.sum 24 fun d => dif (CAP.slot 1024 r.coeff d) (2^1023) * power X0 d

theorem coeff_val (r : Row) (x : ℝ) : (coeff r).val x 0 0 = pEvalG par r.coeff x := by
  simp only [coeff, val_sum, val_mul, val_dif, val_power, val_X0]
  rw [pEvalG, ← Fin.sum_univ_eq_sum_range]
  simp only [coefZG, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, par]
  rfl

def rootsP (i j : I) (t : F) :=
  polyS i j j t t (nat 1) + polyS i i j (nat 1) t t + polyS i j i t (nat 1) t +
  polyS j i i t t (nat 1) + polyS j j i (nat 1) t t + polyS j i j t (nat 1) t

def zonalP (i j : I) (t : F) : F :=
  divide (nat 2) (2^84) * sigma 10 fun k =>
    (T17.Inner.K.sum 17 fun r => dif (Raw.z k i r) (2^44) * dif (Raw.z k j r) (2^44)) *
      leg t (k.val+1)

def liability (i j : I) (t : F) :=
  let shares := sigma 17 fun k => if i ≠ k ∧ j ≠ k then shareP i j k t else nat 0
  let ε : F := divide (nat (Raw.eps i j)) (2^84)
  shares + rootsP i j t + zonalP i j t - extraP i j t - ε

def identity (i j : I) : F :=
  let r := read i j
  let t : F := nat 1 - divide (X0 * X0) 2
  coeff r - nat r.scale * (nat 1 - X0 * liability i j t)

def matchesRow (i j : I) := zeroTest (identity i j)

theorem rootsP_val (i j : I) (t : F) (x : ℝ) :
    (rootsP i j t).val x 0 0 = Raw.aim.R i j (t.val x 0 0) := by
  simp only [rootsP, val_add, val_polyS, val_nat, Nat.cast_one, Certificate.R]

set_option maxHeartbeats 3000000 in
private theorem leg9 (u : ℝ) : Packed.leg 9 u = Separation.p9 u := by
  norm_num [Packed.leg, CAP.Wsos.qV, CAP.Wsos.qPair, Nat.factorial, Separation.p9]
  ring

set_option maxHeartbeats 3000000 in
private theorem leg10 (u : ℝ) : Packed.leg 10 u = Separation.p10 u := by
  norm_num [Packed.leg, CAP.Wsos.qV, CAP.Wsos.qPair, Nat.factorial, Separation.p10]
  ring

theorem leg_eq (n : ℕ) (u : ℝ) : legendre n u = Packed.leg n u :=
  if h : n = 9 then by simpa [legendre, h] using (leg9 u).symm
  else if h' : n = 10 then by simpa [legendre, h'] using (leg10 u).symm
  else by simp [legendre, h, h']

theorem zonalP_val (i j : I) (t : F) (x : ℝ) :
    (zonalP i j t).val x 0 0 = Raw.aim.Z i j (t.val x 0 0) := by
  simp only [zonalP, val_mul, val_divide _ _ (by decide : 0 < 2^84), val_nat,
    val_sigma, val_sum, val_dif, val_leg]
  simp only [Raw.aim, Raw.cert, Certificate.Z, Packed.gram, Raw.Z, Raw.signed, Int.cast_sum,
    Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat, leg_eq]
  rw [show (2:ℝ) / 2 ^ 84 = 1 / 2 ^ 84 * 2 by ring]
  rfl

theorem liability_val (i j : I) (t : F) (x : ℝ) :
    (liability i j t).val x 0 0 =
    (∑ k, if i ≠ k ∧ j ≠ k then Raw.aim.share i j k (t.val x 0 0) else 0) +
    Raw.aim.R i j (t.val x 0 0) + Raw.aim.Z i j (t.val x 0 0) -
    pairAt i j (t.val x 0 0) - Raw.aim.eps i j := by
  simp only [liability, val_add, val_sub, rootsP_val, zonalP_val, val_sigma, val_extraP,
    val_divide _ _ (by decide : 0 < 2^84), apply_ite (fun a : F => a.val x 0 0), val_shareP,
    val_nat, Nat.cast_pow, Nat.cast_zero, Nat.cast_ofNat]
  rfl


end T17.Exterior.Minor
