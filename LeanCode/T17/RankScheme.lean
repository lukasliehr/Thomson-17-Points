import T17.RankModel
import T17.RankPoints
import T17.RankRadialProof

/-!
# The real expression checked on a triple
The signs refer to ordinary Gram entries. The three pairs are ij, ik and jk.
Every force multiplier uses its own error allowance.
-/
noncomputable section
namespace T17.Rank
open Finset T17.Inner Labels

structure Scheme where
  s : Shares
  c : ℝ
  z : Zonal.Weights
  a : Bool → Radial.Row
  amp : Fin 12 → Fin 16 → Side → ℝ

namespace Scheme

variable (D : Scheme) (q : ℕ) (Y : Config)

def weights (i j : Label) := (D.a (edge q i j)).weight (gram Y i j)

def columns : Roots where
  count := 12
  rank := 16
  amp := fun i m r j => if i = j then 0 else D.amp m r (side q Y i j)

def model : Model where
  c := D.c
  z := D.z
  roots := D.columns q Y
  st := D.weights q Y
  approx := fun i j => (D.a (edge q i j)).potential (gram Y i j)

def kernel (x y w : Side) : ℝ :=
  ∑ m, ∑ r, D.amp m r x * D.amp m r y * Q m x.t y.t w.t

def pair (x : Side) : ℝ :=
  (D.a x.e).potential x.t - 2 * D.kernel x x ⟨false,1⟩ - 2 * Zonal.total D.z x.t

def correction (x y w : Side) : ℝ :=
  (w.t - x.t*y.t) * (D.a x.e).weight x.t * (D.a y.e).derivative y.t -
    (D.a x.e).bound * (D.a y.e).tolerance

def term (x y w : Side) : ℝ := D.kernel x y w - D.correction x y w

def mixed (x y w : Side) : ℝ :=
  D.term x y w + D.term y x w + D.term x w y + D.term w x y + D.term y w x + D.term w y x

def slack (x y w : Side) : ℝ :=
  -D.c + (D.pair x + D.pair y + D.pair w) / 15 +
    (x.bonus D.s y w + y.bonus D.s x w + w.bonus D.s x y) - D.mixed x y w

theorem weights_swap (i j : Label) : D.weights q Y i j = D.weights q Y j i := by
  rw [weights, weights, edge_swap q i j, show gram Y i j = gram Y j i from real_inner_comm _ _]

theorem root (i j k : Label) (h : i ≠ j) (h' : i ≠ k) :
    (D.columns q Y).S Y i j k = D.kernel (side q Y i j) (side q Y i k) (side q Y j k) := by
  simp only [Roots.S, columns, if_neg h, if_neg h', kernel, side]
  rfl

theorem zero : rootConst ((D.model q Y).mixed Y) = 0 := by
  simp [rootConst, Model.mixed, model, columns, mixedForce, Roots.S]

theorem pair_eq (ha : admissible Y) (i j : Label) (h : i ≠ j) :
    (D.model q Y).pairPart Y i j = D.pair (side q Y i j) := by
  have diag (u v) : (D.columns q Y).S Y u u v = 0 := by simp [columns, Roots.S]
  have diag' (u v) : (D.columns q Y).S Y u v u = 0 := by simp [columns, Roots.S]
  have he (k) : side q Y k k = ⟨false,1⟩ := by simp [side, edge_diag, gram, ha.2]
  simp only [Model.pairPart, model, rootPair, diag, diag', D.root q Y i j j h h,
    D.root q Y j i i h.symm h.symm, he, side_swap q Y j i, pair]
  simp only [side, add_zero, two_mul]

end Scheme
end T17.Rank

