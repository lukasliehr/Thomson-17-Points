import T17.InnerMinorSound
import CAP.UniPos.PolySound
import Mathlib.Tactic.Positivity

/-!
# Univariate certificates for the force and radial approximations

Use a single layout for all chord substitutions.  A coefficient identity
in the packed polynomial ring is checked independently of positivity on
the claimed dyadic partition. The two outer square tests keep the
intervals closed.
-/
noncomputable section
namespace T17.Curves
open Inner.K CAP.UniPos

def pack : CAP.Wsos.Params := ⟨2048, 52, 2704, 140609, 51, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem inj : CAP.Wsos.LayoutInj 51 52 2704 :=
  fun a b c d e f h₁ h₂ he =>
    have hc : c = f := by omega
    by omega

theorem good : Good pack := ⟨inj, by decide, by decide, by decide, by decide⟩

abbrev F := E pack

def params : PParams := ⟨51,768,768,4096,60,0,0⟩

structure Row where
  coeff : ℕ
  den : ℕ
  start : ℕ
  cuts : List ℕ

def fromRow (r : Row) : F :=
  Inner.K.sum 52 fun i => dif (CAP.slot 768 r.coeff i) (2^767) * power X0 i

theorem read_row (r : Row) (x : ℝ) :
    (fromRow r).val x 0 0 = pEvalG params r.coeff x := by
  simp only [fromRow, val_sum, val_mul, val_dif, val_power, val_X0]
  rw [pEvalG, ← Fin.sum_univ_eq_sum_range]
  simp only [coefZG, params, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat]
  rfl

def verify (l u : ℕ) (p : F) (r : Row) : Bool :=
  let b := lastCut r.start r.cuts
  Nat.blt 0 r.den && Nat.blt 0 r.start &&
  Nat.ble (r.start*r.start*10^9 + 2*(u*10^6)*2^120) (4*10^9*2^120) &&
  Nat.ble (4*10^9*2^120) (b*b*10^9 + 2*(l*10^6)*2^120) &&
  checkPoly params r.coeff r.start r.cuts &&
  zeroTest (fromRow r - nat r.den * p)

def Covers (l u : ℕ) (t : ℝ) : Prop :=
  t ∈ Set.Icc ((l:ℝ)/1000 - 1) ((u:ℝ)/1000 - 1)

theorem sound {l u : ℕ} {p : F} {r : Row} (h : verify l u p r = true)
    {t : ℝ} (ht : Covers l u t) :
    0 < Real.sqrt (2-2*t) ∧ 0 ≤ p.val (Real.sqrt (2-2*t)) 0 0 := by
  simp only [verify, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  exact
    let ⟨⟨⟨⟨⟨hden,hstart⟩,hl⟩,hu⟩,hc⟩,hz⟩ := h
    have ha := Inner.Minor.endpoints r.start (lastCut r.start r.cuts) (l*10^6) (u*10^6)
      hstart hl hu t
      ⟨by push_cast; linarith only [ht.1], by push_cast; linarith only [ht.2]⟩
    have hs := (checkPoly_sound _ _ _ _ hc (Real.sqrt (2-2*t))
      (by simpa only [params, Nat.cast_zero, sub_zero] using ha.2.1)
      (by simpa only [params, Nat.cast_zero, sub_zero] using ha.2.2)).1
    have he := zero_sound (a:=fromRow r - nat r.den * p) good hz (Real.sqrt (2-2*t)) 0 0
    have eq : pEvalG params r.coeff (Real.sqrt (2-2*t)) =
        (r.den:ℝ) * p.val (Real.sqrt (2-2*t)) 0 0 :=
      by simpa only [val_sub,val_mul,val_nat,read_row, sub_eq_zero] using he
    ⟨ha.1, nonneg_of_mul_nonneg_right (hs.trans_eq eq) (Nat.cast_pos.mpr hden)⟩

end T17.Curves

