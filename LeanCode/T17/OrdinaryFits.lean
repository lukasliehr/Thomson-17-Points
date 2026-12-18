import T17.OrdinarySigns
import CAP.UniPos.PolySound

/-! Exact conversion of all one-dimensional inequalities to chord polynomials. -/
namespace T17.Anchors.PlainProof
noncomputable section
open T17.Inner.K CAP.UniPos T17.Anchors.Local T17.Separation

def par : PParams := ⟨51,704,704,3904,60,0,0⟩

def dims : CAP.Wsos.Params := ⟨1536,52,2704,137905,51,0,0,0,0,0,0,0,0,0,0⟩

theorem good : Good dims := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  change CAP.Wsos.LayoutInj 51 52 2704
  intro a b c d e f h₁ h₂ he
  have cc : c = f := by omega
  omega

abbrev Comp := E dims
def coeff (r : Sign) : Comp :=
  T17.Inner.K.sum 52 fun d => dif (CAP.slot 704 r.coeff d) (2^703) * power X0 d

theorem coeff_val (r : Sign) (x : ℝ) : (coeff r).val x 0 0 = pEvalG par r.coeff x := by
  simp only [coeff, val_sum, val_mul, val_dif, val_power, val_X0]
  rw [pEvalG, ← Fin.sum_univ_eq_sum_range]
  simp only [coefZG, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat, par]
  rfl

def readP (p : List ℤ) (t : Comp) := divide (hornerP t p) (2^76)

@[simp] theorem val_readP (p : List ℤ) (t : Comp) (x : ℝ) :
    (readP p t).val x 0 0 = reading p (t.val x 0 0) := by
  simp only [readP, val_divide _ _ (by decide : 0 < 2^76), val_hornerP,
    Nat.cast_pow, Nat.cast_ofNat, reading]

def compare (s : Sign) (k : Band) (p : Comp) : Bool :=
  checkPoly par s.coeff (start k) s.cuts &&
  decide (0 < s.den) &&
  decide (((start k : ℤ)^2 * 10^10) ≤ (2*10^10 - 2*endpoint k.succ) * 2^120) &&
  decide ((2*10^10 - 2*endpoint k.castSucc) * 2^120 ≤
    ((lastCut (start k) s.cuts : ℤ)^2 * 10^10)) &&
  zeroTest (coeff s - nat s.den * p)

def cubic : Comp := power X0 3
def tau : Comp := productP X0
def tol : Comp := divide (nat 1) (10^10)
def gap (k : Band) := readP (slopeData k) tau * cubic - nat 1

def slopeOK (k : Band) :=
  compare (addData k) k (tol*cubic + gap k) &&
  compare (subData k) k (tol*cubic - gap k)

def radial (n : Fin 11) (k : Band) :=
  divide (scaledPairP (endpointWitness n) cubic (nat 1) tau) 15 -
    cubic * readP (lowerData n k) tau

def lowerOK (n : Fin 11) (k : Band) := compare (rate n k) k (radial n k)

set_option maxHeartbeats 0
set_option maxRecDepth 32000
theorem slope_checked : ∀ k : Band, slopeOK k = true := by decide +kernel
theorem lower0 : ∀ k : Band, lowerOK 0 k = true := by decide +kernel
theorem lower1 : ∀ k : Band, lowerOK 1 k = true := by decide +kernel
theorem lower2 : ∀ k : Band, lowerOK 2 k = true := by decide +kernel
theorem lower3 : ∀ k : Band, lowerOK 3 k = true := by decide +kernel
theorem lower4 : ∀ k : Band, lowerOK 4 k = true := by decide +kernel
theorem lower5 : ∀ k : Band, lowerOK 5 k = true := by decide +kernel
theorem lower6 : ∀ k : Band, lowerOK 6 k = true := by decide +kernel
theorem lower7 : ∀ k : Band, lowerOK 7 k = true := by decide +kernel
theorem lower8 : ∀ k : Band, lowerOK 8 k = true := by decide +kernel
theorem lower9 : ∀ k : Band, lowerOK 9 k = true := by decide +kernel
theorem lower10 : ∀ k : Band, lowerOK 10 k = true := by decide +kernel

private theorem all11 (p : Fin 11 → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (h4 : p 4)
    (h5 : p 5)
    (h6 : p 6)
    (h7 : p 7)
    (h8 : p 8)
    (h9 : p 9)
    (h10 : p 10)
    (n : Fin 11) : p n := by fin_cases n <;> assumption

theorem lower_checked : ∀ n : Fin 11, ∀ k : Band, lowerOK n k = true :=
  all11 (fun n => ∀ k : Band, lowerOK n k = true)
    lower0 lower1 lower2 lower3 lower4 lower5 lower6 lower7 lower8 lower9 lower10

end
end T17.Anchors.PlainProof

