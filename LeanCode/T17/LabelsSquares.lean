import T17.LabelsAnchorSum
import T17.RankModel

/-! C08. Complete the real and imaginary squares of all marked anchor
blocks before interpolation. The vectors use the full matrix dimension.
Setting the trailing coordinate of the test vector to zero selects the
leading block. The shift vectors encode the appended columns. -/
namespace T17.Anchors
open Matrix Finset Separation T17.Inner CAP.ThreePoint
noncomputable section

/-- A sum of anchored quadratic kernels and the corresponding affine lower
bound. The only constructors needed below are zero, addition and checkedBlock. -/
structure Squares where
  terms : Triple
  linear : I → ℝ
  cost : ℝ
  valid : (∑ i, linear i) - cost ≤ sum3 terms

namespace Squares

def zero : Squares where
  terms := fun _ _ _ => 0
  linear := fun _ => 0
  cost := 0
  valid := by simp [sum3]

def add (a b : Squares) : Squares where
  terms := a.terms + b.terms
  linear := a.linear + b.linear
  cost := a.cost + b.cost
  valid := by
    simp only [Pi.add_apply,sum_add_distrib,sum3]
    linarith only [show (∑ k, a.linear k) - a.cost ≤ ∑ i,∑ j,∑ k, a.terms i j k from a.valid,
      show (∑ k, b.linear k) - b.cost ≤ ∑ i,∑ j,∑ k, b.terms i j k from b.valid]

abbrev Vec (b : Block) := Fin b.par.n → ℝ

def pairing (b : Block) (x y : Vec b) : ℝ := x ⬝ᵥ (b.matrix *ᵥ y)

theorem affine {b : Block} (h : b.matrix.PosDef) (x e : Vec b) :
    pairing b x e + pairing b e x - pairing b e e ≤ pairing b x x :=
  have hn := h.posSemidef.dotProduct_mulVec_nonneg (x - e)
  by
    simp only [star_trivial,mulVec_sub,sub_dotProduct,dotProduct_sub] at hn
    linarith only [show 0 ≤ pairing b x x - pairing b e x - (pairing b x e - pairing b e e) from hn]

theorem expansion {b : Block} (h : b.matrix.PosDef) (x : I → Vec b) (e : Vec b) :
    (∑ k, (pairing b (x k) e + pairing b e (x k))) - pairing b e e ≤
      ∑ j, ∑ k, pairing b (x j) (x k) := by
  rw [sum_comm (f := fun i j => pairing b (x i) (x j))]
  simpa only [pairing, sum_add_distrib, mulVec_sum, sum_dotProduct, dotProduct_sum]
    using affine h (∑ k, x k) e

def checkedBlock {w : Witness} (hw : w ∈ witnesses) {b : Block} (hb : b ∈ w.blocks)
    (p : I → I → Vec b) (e : I → Vec b) : Squares where
  terms i j k := pairing b (p i j) (p i k)
  linear k := ∑ i, (pairing b (p i k) (e i) + pairing b (e i) (p i k))
  cost := ∑ i, pairing b (e i) (e i)
  valid := by
    rw [sum_comm, ← sum_sub_distrib]
    exact sum_le_sum (fun i _ => expansion (positive hw hb) (p i) (e i))

structure BlockVectors (b : Block) where
  re : I → I → Vec b
  im : I → I → Vec b
  reShift : I → Vec b
  imShift : I → Vec b

def fromWitness {w : Witness} (hw : w ∈ witnesses) (p : ∀ b, BlockVectors b) : Squares :=
  w.blocks.attach.foldr (fun b acc =>
    let q := p b.val
    add (add (checkedBlock hw b.property q.re q.reShift)
      (checkedBlock hw b.property q.im q.imShift)) acc) zero

def bonus (s : Squares) (i j k : I) :=
  s.linear k + (s.linear i + s.linear j - s.cost) / 15

theorem bonus_le (s : Squares) {i j : I} (hij : i ≠ j) :
    ∑ k ∈ others i j, s.bonus i j k ≤ sum3 s.terms := by
  simp only [bonus,sum_add_distrib,sum_const,others_card hij,nsmul_eq_mul,Nat.cast_ofNat,
    sum_anchors hij s.linear]
  linarith only [s.valid]

end Squares
end
end T17.Anchors

