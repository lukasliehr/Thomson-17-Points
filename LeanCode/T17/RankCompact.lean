import T17.RankScreen
import CAP.PSD.GramSound

/-!
# Packed dot products for the integer rank matrices
Rows are fixed-width biased integers. Lean4CAP's central convolution digit
evaluates all 17 summands. The correction for the bias is exact.
-/
noncomputable section
namespace T17.Rank.Fast
open CAP CAP.PSD Matrix
open scoped Matrix
open Labels (allV allPairs allV_sound allPairs_sound)

set_option maxHeartbeats 100000

def width : ℕ := 136
def bias : ℕ := Nat.shiftLeft 1 64
def row (x : ℕ) (i : Label) := slot (Nat.mul 17 width) x i.val

def usable (x : ℕ) : Bool := allV fun i => colOk width 17 65 (row x i)

def raw (x : ℕ) : Raw := Matrix.of fun i j => (slot width (row x i) j.val : ℤ) - bias

def terms (x : ℕ) := dotP width 17 x (ones width 17)

def dot (x y : ℕ) : ℤ :=
  let z := dotP width 17 x (revP width y 17)
  ((Nat.add z (Nat.mul 17 (Nat.mul bias bias)) : ℕ) : ℤ) -
    ((Nat.mul bias (Nat.add (terms x) (terms y)) : ℕ) : ℤ)

theorem dot_eq {x y : ℕ} (hx : colOk width 17 65 x = true)
    (hy : colOk width 17 65 y = true) :
    dot x y = ∑ k : Fin 17, ((slot width x k : ℤ) - bias) * ((slot width y k : ℤ) - bias) :=
  have hp := colOk_sound width 17 65 x (by decide) (by decide) hx
  have hq := colOk_sound width 17 65 y (by decide) (by decide) hy
  have hz := dotP_eq width 17 65 5 x y (by decide) (by decide) (by decide) hp.1 hp.2 hq.2
  have ht := dotP_ones width 17 65 5 x (by decide) (by decide) (by decide) hp.1 hp.2
  have hv := dotP_ones width 17 65 5 y (by decide) (by decide) (by decide) hq.1 hq.2
  have hd := sum_offset 17 (slot width x) (slot width y) bias
  by
    rw [← Fin.sum_univ_eq_sum_range (fun k =>
      ((slot width x k : ℤ) - bias) * ((slot width y k : ℤ) - bias))] at hd
    simp only [hd, dot, terms, hz, ht, hv, Nat.add_eq, Nat.mul_eq,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

def product (x y : ℕ) : Raw := Matrix.of fun i j => dot (row x i) (row y j)


theorem composeRows {d : ℕ → ℕ → ℤ} {r : ℕ → Label → ℤ} {P : ℕ → Prop}
    (h : ∀ {x y}, P x → P y → d x y = ∑ k : Label, r x k * r y k)
    (A B : Label → ℕ) (hA : ∀ i, P (A i)) (hB : ∀ i, P (B i)) :
    Matrix.of (fun i j => d (A i) (B j)) =
      (Matrix.of (fun i => r (A i))) * (Matrix.of (fun j => r (B j)))ᵀ :=
  Matrix.ext fun i j => (h (hA i) (hB j)).trans
    (Matrix.mul_apply (M := Matrix.of (fun i => r (A i)))
      (N := (Matrix.of (fun j => r (B j)))ᵀ) (i := i) (k := j)).symm

theorem product_eq {x y : ℕ} (hx : usable x = true) (hy : usable y = true) :
    product x y = raw x * (raw y)ᵀ :=
  composeRows (d := dot) (r := fun z k => (slot width z k : ℤ) - bias)
    (P := fun r => colOk width 17 65 r = true)
    (fun {_ _} => dot_eq) (row x) (row y)
    (allV_sound (f := fun i => colOk width 17 65 (row x i)) hx)
    (allV_sound (f := fun j => colOk width 17 65 (row y j)) hy)

structure Packed where
  graph : ℕ
  B : ℕ
  Z : ℕ
  Y : ℕ
  h : ℤ
  z : ℕ
  threshold : ℤ

namespace Packed

def witness (r : Packed) : Witness where
  B := raw r.B
  Z := raw r.Z
  shift := 0
  h := r.h
  z := fun i => unpack r.z 64 i.val
  threshold := r.threshold
  base := 107881513663
  values := fun i j => (Curve.tree (pairType r.graph i j)).query (raw r.Z i j)

def matchesRows (r : Packed) : Bool :=
  allPairs fun i j => product r.B r.Z i j == raw r.Y i j

def check (r : Packed) : Bool :=
  usable r.B && (usable r.Z && (usable r.Y && (symmetry (raw r.Z) &&
  (decide (0 < r.h) && (decide (0 ≤ r.threshold) && (r.matchesRows &&
  (rowCheck (product r.B r.B - r.h • (1 : Raw)) &&
  (rowCheck (r.h • diagonal r.witness.z - product r.Y r.B) &&
    decide (0 < r.witness.net)))))))))

end Packed
end T17.Rank.Fast

