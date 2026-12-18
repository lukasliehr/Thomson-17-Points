import T17.LabelsOrdered
import T17.InnerCode

/-! The ordinary C08 polynomial as a bounded integer polynomial expression.
All divisions are by fixed positive integers. -/
namespace T17.Anchors.PlainProof
noncomputable section
open T17.Inner.K
open T17.Anchors.Local
open T17.Anchors.Squares
open CAP.Wsos (Params tV)
variable {P : Params}

def intP : ℤ → E P
  | .ofNat n => nat n
  | .negSucc n => minus (nat n.succ)

@[simp] theorem val_intP (n : ℤ) (x y z : ℝ) :
    (intP n : E P).val x y z = (n : ℝ) := by
  cases n <;> simp [intP, val_minus]

def finiteP {n : ℕ} (f : Fin n → E P) : E P :=
  T17.Inner.K.sum n fun i => if h : i < n then f ⟨i,h⟩ else nat 0

@[simp] theorem val_finiteP {n : ℕ} (f : Fin n → E P) (x y z : ℝ) :
    (finiteP f).val x y z = ∑ i, (f i).val x y z := by
  simp [finiteP]

def chebP (u : E P) (k : ℕ) := T17.Inner.K.cheb u k
theorem cheb_eq (t : ℝ) : ∀ k, tV t k = T17.Anchors.cheb t k
  | 0 => rfl
  | 1 => rfl
  | n+2 => by rw [tV, Anchors.cheb, cheb_eq t (n+1), cheb_eq t n]

@[simp] theorem val_chebP (u : E P) (k : ℕ) (x y z : ℝ) :
    (chebP u k).val x y z = Anchors.cheb (u.val x y z) k :=
  (val_cheb u x y z k).trans (cheb_eq _ _)

def coord (t : E P) := divide (nat 1000 * t + nat 133) 867

@[simp] theorem val_coord (t : E P) (x y z : ℝ) :
    (coord t).val x y z = (1000 * t.val x y z + 133) / 867 := by
  simp only [coord, val_divide _ _ (by decide : 0 < 867), val_add, val_mul, val_nat, Nat.cast_ofNat]

def basisP (w : Witness) (b : Block) (t : E P) (l : Fin b.par.n) :=
  if 13 ≤ l.val + mode w b then nat 0 else chebP (coord t) l.val

@[simp] theorem val_basisP (w : Witness) (b : Block) (t : E P) (l : Fin b.par.n) (x y z : ℝ) :
    (basisP w b t l).val x y z = basisAt w b (t.val x y z) l := by
  simp only [basisP, basisAt, apply_ite (fun a : E P => a.val x y z), val_nat,
    Nat.cast_zero, val_chebP, val_coord]

def matrixP (b : Block) (i j : Fin b.par.n) : E P :=
  divide (intP (CAP.PSD.gram b.par b.rows i j)) (2^53)

@[simp] theorem val_matrixP (b : Block) (i j : Fin b.par.n) (x y z : ℝ) :
    (matrixP b i j : E P).val x y z = b.matrix i j := by
  simp only [matrixP, val_divide _ _ (by decide : 0 < 2^53), val_intP, Nat.cast_pow,
    Nat.cast_ofNat, Block.matrix, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  ring

def pairingP (b : Block) (a c : Fin b.par.n → E P) :=
  finiteP fun i => a i * finiteP fun j => matrixP b i j * c j

@[simp] theorem val_pairingP (b : Block) (a c : Fin b.par.n → E P) (x y z : ℝ) :
    (pairingP b a c).val x y z = pairing b
      (fun i => (a i).val x y z) (fun j => (c j).val x y z) := by
  simp only [pairingP, val_finiteP, val_mul, val_matrixP, pairing, dotProduct, Matrix.mulVec]

def multP (w : Witness) (t : E P) :=
  sigma 12 fun k =>
    divide (intP (w.force.getD k.val 0)) (2^52) * chebP (coord t) k.val

@[simp] theorem val_multP (w : Witness) (t : E P) (x y z : ℝ) :
    (multP w t).val x y z = multiplier w (t.val x y z) := by
  simp only [multP, multiplier, val_sigma, val_mul, val_divide _ _ (by decide : 0 < 2^52),
    val_intP, Nat.cast_pow, Nat.cast_ofNat, val_chebP, val_coord]

def sumP {α : Type} (l : List α) (f : α → E P) :=
  l.foldr (fun b s => f b + s) (nat 0)

@[simp] theorem val_sumP {α : Type} (l : List α) (f : α → E P) (x y z : ℝ) :
    (sumP l f).val x y z = (l.map fun b => (f b).val x y z).sum := by
  induction l with
  | nil => simp [sumP]
  | cons a l ih => simpa only [show sumP (a::l) f = f a + sumP l f from rfl, val_add,
      List.map_cons, List.sum_cons] using congrArg ((f a).val x y z + ·) ih

def rootP (w : Witness) (r s t : E P) :=
  sumP w.blocks fun b =>
    circ r s t (mode w b) * pairingP b (basisP w b r) (basisP w b s)

@[simp] theorem val_rootP (w : Witness) (r s t : E P) (x y z : ℝ) :
    (rootP w r s t).val x y z = root w (r.val x y z) (s.val x y z) (t.val x y z) := by
  simp only [rootP, root, val_sumP, val_mul, val_circ, val_pairingP, val_basisP]

def hornerP (t : E P) : List ℤ → E P
  | [] => nat 0
  | a::v => intP a + t * hornerP t v

@[simp] theorem val_hornerP (t : E P) (l : List ℤ) (x y z : ℝ) :
    (hornerP t l).val x y z = Rank.Zonal.eval (t.val x y z) l := by
  induction l <;> simp [hornerP, Rank.Zonal.eval, *]

def harmonicP (k : Fin 18) (t : E P) :=
  divide (hornerP t (Rank.Zonal.leg k).num) (Rank.Zonal.leg k).denominator

@[simp] theorem val_harmonicP (k : Fin 18) (t : E P) (x y z : ℝ) :
    (harmonicP k t).val x y z = (Rank.Zonal.leg k).val (t.val x y z) :=
  have h : 0 < (Rank.Zonal.leg k).denominator :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Rank.Zonal.leg_ok k)).1
  by rw [harmonicP, val_divide _ _ h, val_hornerP, Rank.Zonal.Formula.val]

def weightP (w : Witness) (k : Fin 18) : E P :=
  divide (nat (w.leg.getD k.val 0)) (2^52)

@[simp] theorem val_weightP (w : Witness) (k : Fin 18) (x y z : ℝ) :
    (weightP w k : E P).val x y z = (weights w k)^2 := by
  simp only [weightP, weights_sq, weight, val_divide _ _ (by decide : 0 < 2^52),
    val_nat, Nat.cast_pow, Nat.cast_ofNat]

def zonalP (w : Witness) (t : E P) :=
  sigma 18 fun k => weightP w k * harmonicP k t

def massP (w : Witness) : E P := sigma 18 (weightP w)

@[simp] theorem val_zonalP (w : Witness) (t : E P) (x y z : ℝ) :
    (zonalP w t).val x y z = Rank.Zonal.total (weights w) (t.val x y z) := by
  simp only [zonalP, Rank.Zonal.total, val_sigma, val_mul, val_weightP, val_harmonicP]

@[simp] theorem val_massP (w : Witness) (x y z : ℝ) :
    (massP w : E P).val x y z = Rank.Zonal.mass (weights w) := by
  simp only [massP, Rank.Zonal.mass, val_sigma, val_weightP]

def scaledTermP (w : Witness) (d j r s t : E P) :=
  d * rootP w r s t + multP w r * (j * (t-r*s))

@[simp] theorem val_scaledTermP (w : Witness) (d j r s t : E P) (x y z : ℝ) :
    (scaledTermP w d j r s t).val x y z =
      scaledTerm w (d.val x y z) (j.val x y z) (r.val x y z) (s.val x y z) (t.val x y z) := by
  simp only [scaledTermP, scaledTerm, val_add, val_mul, val_sub, val_rootP, val_multP]

def scaledPairP (w : Witness) (d i r : E P) :=
  let a := scaledTermP w d i r r (nat 1)
  (nat 2 - nat 2*r)*i - (a+a) - d * (nat 2 * zonalP w r)

@[simp] theorem val_scaledPairP (w : Witness) (d i r : E P) (x y z : ℝ) :
    (scaledPairP w d i r).val x y z = scaledPair w (d.val x y z) (i.val x y z) (r.val x y z) := by
  simp only [scaledPairP, scaledPair, val_sub, val_add, val_mul, val_nat, val_zonalP,
    val_scaledTermP, Nat.cast_one, Nat.cast_ofNat]

def debitP (w : Witness) : E P :=
  divide (nat w.bound) (2^52) + divide (intP w.tau) (2^52) +
    divide (nat 17 * massP w) 680

@[simp] theorem val_debitP (w : Witness) (x y z : ℝ) :
    (debitP w : E P).val x y z =
      bound w + τ w + 17 * Rank.Zonal.mass (weights w) / 680 := by
  simp only [debitP, val_add, val_divide _ _ (by decide : 0 < 2^52),
    val_divide _ _ (by decide : 0 < 680), val_mul, val_nat, val_intP, val_massP,
    Nat.cast_pow, Nat.cast_ofNat, bound, τ]

def polyP (w : Witness) (d i j k r s t : E P) :=
  divide (scaledPairP w d i r) 15 + divide (scaledPairP w d j s) 15 +
    divide (scaledPairP w d k t) 15 -
    (scaledTermP w d j r s t + scaledTermP w d i s r t +
     scaledTermP w d k r t s + scaledTermP w d i t r s +
     scaledTermP w d k s t r + scaledTermP w d j t s r) -
    d * debitP w

@[simp] theorem val_polyP (w : Witness) (d i j k r s t : E P) (x y z : ℝ) :
    (polyP w d i j k r s t).val x y z =
      Local.poly w (d.val x y z) (i.val x y z) (j.val x y z) (k.val x y z)
        (r.val x y z) (s.val x y z) (t.val x y z) := by
  simp only [polyP, Local.poly, val_add, val_sub, val_mul,
    val_divide _ _ (by decide : 0 < 15), val_scaledTermP, val_scaledPairP, val_debitP,
    Nat.cast_ofNat]

def productP (a : E P) := nat 1 - divide (a*a) 2

@[simp] theorem val_productP (a : E P) (x y z : ℝ) :
    (productP a).val x y z = 1-(a.val x y z)^2/2 := by
  simp only [productP, val_sub, val_nat, val_divide _ _ (by decide : 0 < 2), val_mul,
    Nat.cast_one, Nat.cast_ofNat, pow_two]

def plainP (w : Witness) (a b c : E P) :=
  polyP w (power (a*b*c) 3) (power (b*c) 3) (power (a*c) 3) (power (a*b) 3)
    (productP a) (productP b) (productP c)

@[simp] theorem val_plainP (w : Witness) (a b c : E P) (x y z : ℝ) :
    (plainP w a b c).val x y z = plain w (a.val x y z) (b.val x y z) (c.val x y z) := by
  simp only [plainP, plain, val_polyP, val_power, val_mul, val_productP]

end
end T17.Anchors.PlainProof
