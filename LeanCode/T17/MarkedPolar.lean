import T17.MarkedFormula
import T17.MarkedPolarData

/-! A degree-twelve minorant for each univariate polar term. The exact
remainder in a normalized variable is bounded by the sum of its absolute
coefficients. All signs and coefficient identities are checked in Lean. -/
noncomputable section
namespace T17.Anchors.MarkCode
open T17.Inner.K T17.Anchors.Local T17.Anchors.PlainProof

def polarValue (w : Witness) (t : ℝ) := (polar w t + polar w t - decay w t) / 15

variable {A : CAP.Wsos.Params}

def radialP (w : Witness) (t : E A) :=
  let q := sumP w.blocks (fun b => (projection w b t t (nat 1) (nat 0)).1)
  let trace := sumP w.blocks (fun b => diagP w b t + diagP w b t)
  divide (q + q - trace) 15

theorem val_radialP (w : Witness) (t : E A) (x y z : ℝ) :
    (radialP w t).val x y z = polarValue w (t.val x y z) := by
  simp only [radialP,polarValue,polar,decay,val_add,val_sub,val_sumP,val_re,val_diagP,
    val_divide _ _ (by decide : 0 < 15),val_nat,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

def packP : CAP.Wsos.Params := ⟨4096,65,4225,270401,64,0,0,0,0,0,0,0,0,0,0⟩
theorem packP_good : Good packP :=
  have hl : CAP.Wsos.LayoutInj 64 65 4225 :=
    fun a b c d e f h₁ h₂ he =>
      have h : c = f := by omega
      by omega
  ⟨hl,by decide,by decide,by decide,by decide⟩

abbrev Expr := E packP

def point (q : Polar) (x : ℝ) :=
  ((q.lo:ℝ) + q.hi + ((q.hi:ℝ)-q.lo)*x)/2000

def rawTest (q : Polar) (w : Witness) : Expr :=
  let t := divide (intP q.lo + intP q.hi + (intP q.hi-intP q.lo)*X0) 2000
  nat q.den * (radialP w t - divide (hornerP t q.low) (2^76)) -
    (nat q.offset + X0 * hornerP X0 q.tail)

theorem raw_val (q : Polar) (w : Witness) (x : ℝ) :
    (rawTest q w).val x 0 0 =
      (q.den:ℝ) * (polarValue w (point q x) - reading q.low (point q x)) -
        (q.offset + x * Rank.Zonal.eval x q.tail) := by
  simp only [rawTest,val_radialP,val_mul,val_add,val_sub,val_intP,val_hornerP,
    val_X0,val_nat,val_divide _ _ (by decide : 0 < 2000),
    val_divide _ _ (by decide : 0 < 2^76),reading,Nat.cast_pow,Nat.cast_ofNat,point]

def polarOK (n : Fin 11) : Bool :=
  let q := row n
  decide (q.lo < q.hi ∧ 0 < q.den ∧ (q.tail.map Int.natAbs).sum ≤ q.offset) &&
    zeroTest (rawTest q (endpointWitness n))

theorem horner_bound {x : ℝ} (hx : |x| ≤ 1) (s : List ℤ) :
    |Rank.Zonal.eval x s| ≤ ((s.map Int.natAbs).sum : ℕ) := by
  induction s with
  | nil => simp [Rank.Zonal.eval]
  | cons a l ih =>
    have hp := ((abs_mul x _).le.trans
      ((mul_le_mul_of_nonneg_right hx (abs_nonneg (Rank.Zonal.eval x l))).trans
        ((one_mul _).trans_le ih)))
    simpa [Rank.Zonal.eval] using
      ((abs_add_le (a:ℝ) _).trans (add_le_add (le_refl |(a:ℝ)|) hp))

theorem polar_low {n : Fin 11} (h : polarOK n = true) {t : ℝ}
    (ht : (row n).lo ≤ 1000*t ∧ 1000*t ≤ (row n).hi) :
    reading (row n).low t ≤ polarValue (endpointWitness n) t :=
  let q := row n
  let ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hw,hp,hc⟩ := of_decide_eq_true h₁
  let x : ℝ := (2000*t-q.lo-q.hi) / ((q.hi:ℝ)-q.lo)
  have hpos : 0 < (q.hi:ℝ)-q.lo := sub_pos.mpr (by exact_mod_cast hw)
  have hx : |x| ≤ 1 :=
    abs_le.mpr ⟨(le_div_iff₀ hpos).mpr (by linarith only [ht.1]),
      (div_le_iff₀ hpos).mpr (by linarith only [ht.2])⟩
  have he : point q x = t := by
    rw [point, show ((q.hi:ℝ)-q.lo)*x = 2000*t-q.lo-q.hi from mul_div_cancel₀ _ hpos.ne']
    ring
  have ht₁ := zero_sound (a := rawTest q (endpointWitness n)) packP_good h₂ x 0 0
  by
    rw [raw_val,he] at ht₁
    exact
      have hp' : 0 < (q.den:ℝ) := Nat.cast_pos.mpr hp
      have hb : |x * Rank.Zonal.eval x q.tail| ≤ (q.offset:ℝ) :=
        (abs_mul x _).le.trans ((mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans
          ((one_mul _).trans_le ((horner_bound hx q.tail).trans (Nat.cast_le.mpr hc))))
      sub_nonneg.mp (nonneg_of_mul_nonneg_right
        (by linarith only [ht₁,(abs_le.mp hb).1]) hp')

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem example_zero : polarOK 0 = true := by decide +kernel
theorem example_one : polarOK 10 = true := by decide +kernel

end T17.Anchors.MarkCode
