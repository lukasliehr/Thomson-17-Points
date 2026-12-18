import T17.InnerCode
import T17.InnerMinorData
import CAP.UniPos.PolySound

/-! Reduction of the 136 one-variable assertions to signed polynomial
identities and checked sign intervals. -/

noncomputable section
namespace T17.Inner.Minor
open K CAP.UniPos CAP.Enum

/-- Sixteen possible degrees before the chord substitution (including
padded zero terms), followed by multiplication by the chord. -/
def pack : CAP.Wsos.Params := ⟨1024, 34, 1156, 38149, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem pack_good : Good pack := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  change CAP.Wsos.LayoutInj 33 34 1156
  intro a b c d e f h₁ h₂ he
  have cc : c = f := by omega
  omega

abbrev F := E pack

def read (i j : I) := rows.getD (Raw.pi i j) ⟨0,0,0,[]⟩

def chordCheck (i j : I) : Bool :=
  let r := read i j
  let b := lastCut r.start r.cuts
  (i.val ≥ j.val) || (
    Nat.blt (Raw.pi i j) rows.length &&
    Nat.blt 0 r.scale &&
    Nat.blt 0 r.start &&
    Nat.ble (r.start*r.start*10^9 + 2*atPair upper i j*2^120) (4*10^9*2^120) &&
    Nat.ble (4*10^9*2^120) (b*b*10^9 + 2*atPair lower i j*2^120))

set_option maxHeartbeats 0 in
theorem chord_ok : Labels.allPairs chordCheck = true := by decide +kernel

def coeff (r : Row) : F :=
  K.sum 18 fun d => dif (CAP.slot 512 r.coeff d) (2^511) * power X0 d

theorem coeff_val (r : Row) (x : ℝ) : (coeff r).val x 0 0 = pEvalG par r.coeff x := by
  simp only [coeff, val_sum, val_mul, val_dif, val_power, val_X0]
  rw [pEvalG, ← Fin.sum_univ_eq_sum_range]
  simp only [coefZG, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, par]
  rfl

def R (i j : I) (t : F) :=
  S i j j t t (nat 1) + S i i j (nat 1) t t + S i j i t (nat 1) t +
  S j i i t t (nat 1) + S j j i (nat 1) t t + S j i j t (nat 1) t

def Z (i j : I) (t : F) : F :=
  divide (nat 2) (2^80) * sigma 8 fun k =>
    (K.sum 17 fun r => dif (Raw.z k i r) (2^44) * dif (Raw.z k j r) (2^44)) *
      leg t (k.val+1)

def liability (i j : I) (t : F) :=
  let shares := sigma 17 fun k => if i ≠ k ∧ j ≠ k then sh i j k t else nat 0
  let τ : F := divide (nat (atPair centres i j)) (2^40) - nat 1
  let ε : F := divide (nat (Raw.eps i j)) (2^80)
  shares + R i j t + Z i j t + divide (power (t-τ) 2) 2500 - ε

def identity (i j : I) : F :=
  let r := read i j
  let t : F := nat 1 - divide (X0 * X0) 2
  coeff r - nat r.scale * (nat 1 - X0 * liability i j t)

def matchesRow (i j : I) := zeroTest (identity i j)

theorem R_val (i j : I) (t : F) (x : ℝ) :
    (R i j t).val x 0 0 = Raw.i180.R i j (t.val x 0 0) := by
  simp only [R, val_add, val_S, val_nat, Nat.cast_one, Certificate.R]

theorem Z_val (i j : I) (t : F) (x : ℝ) :
    (Z i j t).val x 0 0 = Raw.i180.Z i j (t.val x 0 0) := by
  simp only [Z, val_mul, val_divide _ _ (by decide : 0 < 2^80), val_nat,
    val_sigma, val_sum, val_dif, val_leg]
  simp only [Raw.i180, Raw.cert, Certificate.Z, Packed.gram, Raw.Z, Raw.signed, Int.cast_sum,
    Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2:ℝ) / 2 ^ 80 = 1 / 2 ^ 80 * 2 by ring]
  rfl

theorem liability_val {i j : I} (hn : i < j) (t : F) (x : ℝ) :
    (liability i j t).val x 0 0 =
    (∑ k, if i ≠ k ∧ j ≠ k then Raw.i180.share i j k (t.val x 0 0) else 0) +
    Raw.i180.R i j (t.val x 0 0) + Raw.i180.Z i j (t.val x 0 0) +
    (t.val x 0 0 - centre i j)^2 / 2500 - Raw.i180.eps i j := by
  simp only [liability, val_add, val_sub, R_val, Z_val, val_sigma, val_power,
    val_divide _ _ (by decide : 0 < 2^40), val_divide _ _ (by decide : 0 < 2^80),
    val_divide _ _ (by decide : 0 < 2500), apply_ite (fun a : F => a.val x 0 0), val_sh hn.ne,
    val_nat, Nat.cast_pow, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, centre]
  rfl

end T17.Inner.Minor

