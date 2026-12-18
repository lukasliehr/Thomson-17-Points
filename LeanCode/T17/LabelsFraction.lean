import T17.OrdinaryFitDefs
import T17.LabelsShift
import T17.RankExpression

/-! Rational expression for the C08 ordinary comparison in a Gram box. -/
namespace T17.Anchors.PlainProof
open T17.Rank (Fraction)
open T17.Rank.Fraction
open T17.Anchors.Local T17.Anchors.Squares
noncomputable section
namespace F

variable (x y z : ℝ)

def sum {n : ℕ} (f : Fin n → Fraction) : Fraction :=
  total (fun i => if h : i < n then f ⟨i,h⟩ else 0) n

theorem sum_val {n : ℕ} (f : Fin n → Fraction) :
    val x y z (sum f) = ∑ i, val x y z (f i) := by
  simp only [sum,total_val,dif_pos (Fin.isLt _), Fin.eta]

def list {α : Type} (l : List α) (f : α → Fraction) : Fraction :=
  List.rec 0 (fun a _ p => f a + p) l

theorem list_val {α : Type} (l : List α) (f : α → Fraction) :
    val x y z (list l f) = (l.map fun b => val x y z (f b)).sum := by
  induction l with
  | nil => exact zero_val x y z
  | cons a l h =>
    exact (add_val x y z (f a) (list l f)).trans
      ((congrArg (val x y z (f a) + ·) h).trans (List.sum_cons ..).symm)

def coord (t : Fraction) := (lit 1000*t + lit 133).divBy 867

theorem coord_val (t : Fraction) :
    val x y z (coord t) = (1000 * val x y z t + 133)/867 := by
  simp only [coord,divBy_val _ _ _ _ (by decide : 0 < 867),add_val,mul_val,lit_val,
    Int.cast_ofNat,Nat.cast_ofNat]

theorem same_cheb (t : ℝ) : ∀ m, Rank.Poly.cheb t m = T17.Anchors.cheb t m
  | 0 => rfl
  | 1 => rfl
  | m+2 => by rw [Rank.Poly.cheb,Anchors.cheb,same_cheb t m,same_cheb t (m+1)]

def basis (w : Witness) (b : Block) (t : Fraction) (l : Fin b.par.n) : Fraction :=
  if 13 ≤ l.val + mode w b then 0 else (Rank.Fraction.cheb (coord t) l.val).1

theorem basis_val (w : Witness) (b : Block) (t : Fraction) (l : Fin b.par.n) :
    val x y z (basis w b t l) = basisAt w b (val x y z t) l := by
  simp only [basis,basisAt,apply_ite (val x y z),zero_val,(Rank.Fraction.cheb_val _ _ _ _ _).1,
    coord_val,same_cheb]

def matrix (b : Block) (i j : Fin b.par.n) :=
  (lit (CAP.PSD.gram b.par b.rows i j)).divBy (2^53)

theorem matrix_val (b : Block) (i j : Fin b.par.n) :
    val x y z (matrix b i j) = b.matrix i j := by
  simp only [matrix,divBy_val _ _ _ _ (by decide : 0 < 2^53),lit_val,Nat.cast_pow,
    Nat.cast_ofNat,Block.matrix,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
  ring

def pair (b : Block) (r s : Fin b.par.n → Fraction) :=
  sum fun i => r i * sum fun j => matrix b i j * s j

theorem pair_val (b : Block) (r s : Fin b.par.n → Fraction) :
    val x y z (pair b r s) = pairing b (fun i => val x y z (r i)) (fun j => val x y z (s j)) := by
  simp only [pair,sum_val,mul_val,matrix_val,pairing,dotProduct,Matrix.mulVec]

def mult (w : Witness) (t : Fraction) :=
  total (fun k => (lit (w.force.getD k 0)).divBy (2^52) * (Rank.Fraction.cheb (coord t) k).1) 12

theorem mult_val (w : Witness) (t : Fraction) :
    val x y z (mult w t) = multiplier w (val x y z t) := by
  simp only [mult,multiplier,total_val,mul_val,divBy_val _ _ _ _ (by decide : 0 < 2^52),
    lit_val,Nat.cast_pow,Nat.cast_ofNat,(Rank.Fraction.cheb_val _ _ _ _ _).1,coord_val,same_cheb]

def roots (w : Witness) (r s t : Fraction) :=
  list w.blocks fun b => (recQ r s t (mode w b)).1 * pair b (basis w b r) (basis w b s)

theorem roots_val (w : Witness) (r s t : Fraction) :
    val x y z (roots w r s t) = root w (val x y z r) (val x y z s) (val x y z t) := by
  simp only [roots,root,list_val,mul_val,(recQ_val _ _ _ _ _ _ _).1,pair_val,basis_val]

def read (c : List ℤ) (x : Fraction) := (horner x c).divBy (2^76)

theorem read_val (c : List ℤ) (t : Fraction) :
    val x y z (read c t) = reading c (val x y z t) := by
  simp only [read,reading,divBy_val _ _ _ _ (by decide : 0 < 2^76),horner_val,
    Nat.cast_pow,Nat.cast_ofNat]

def term (f : Approximant) (w : Witness) (j : Band) (r s t : Fraction) :=
  roots w r s t + mult w r * (read (f.slope j) s * (t-r*s))

theorem term_val (f : Approximant) (w : Witness) (j : Band) (r s t : Fraction) :
    val x y z (term f w j r s t) =
      adjusted f w j (val x y z r) (val x y z s) (val x y z t) := by
  simp only [term,adjusted,add_val,roots_val,mult_val,mul_val,read_val,sub_val]

def debit (w : Witness) :=
  (lit w.bound).divBy (2^52) + (lit w.tau).divBy (2^52) +
    (lit 17 * total (fun k => (lit (w.leg.getD k 0)).divBy (2^52)) 18).divBy 680

theorem debit_val (w : Witness) :
    val x y z (debit w) = bound w + τ w + 17 * Rank.Zonal.mass (weights w) / 680 := by
  simp only [debit,bound,τ,Rank.Zonal.mass,weights_sq,weight,total_val,add_val,mul_val,
    divBy_val _ _ _ _ (by decide : 0 < 2^52),divBy_val _ _ _ _ (by decide : 0 < 680),
    lit_val,Int.cast_natCast,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]

end F
end
end T17.Anchors.PlainProof

