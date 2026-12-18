import T17.ExteriorData
import T17.ExteriorWeights

/-! # Integer charges of the C14 force terms

A product is scaled by N. The absolute multiplier is scaled by
2^52 N. The coefficient of a squared error uses the further factor
2 N 2^52, to account for the half and the polynomial error denominator.
All charges are checked per unordered pair.
-/
namespace T17.Exterior
noncomputable section
abbrev I := Fin 17

def N : ℕ := 1445000 * 10^9
def Q : ℕ := 2^52 * N
def R : ℕ := Q * (2 * N * 2^52)
def cell (i j : I) : Box := box (orbit i j)
def size (x : Box) : ℕ := max x.lo.natAbs x.hi.natAbs * 10^9
def spanB (x y : Box) : ℕ :=
  max (x.hi - y.lo).natAbs (y.hi - x.lo).natAbs * 10^9
def shift (x : Box) : ℕ :=
  max (x.lo * 10^9 - x.cen * 1445000).natAbs (x.hi * 10^9 - x.cen * 1445000).natAbs

def W (i j : I) (b : Bool) : ℕ :=
  (wt i j b).natAbs * (if b then shift (cell i j) else N)
def Hspan (i k j : I) : ℕ := spanB (cell j k) (cell i j)

def cost (i k j : I) (b : Bool) : ℕ :=
  let a := fit (orbit i k) b
  if i = j then 0 else if k = j then W i j b * 2 * N * (a .d).err
  else W i j b * (2 * Hspan i k j * (a .p).err + size (cell i j) * (a .f).err)

def bill (i k : I) : ℕ := ∑ j : I, (cost i k j false + cost i k j true)

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem weight_ok : ∀ i j b, W i j b * 4 ≤ Q := by decide +kernel

theorem size_ok : ∀ q : Fin 14, size (box q) ≤ N := by decide +kernel

theorem charge_ok : ∀ i k, i ≠ k →
    bill i k + bill k i ≤ (cell i k).charge * (Q * (2 * N)) := by decide +kernel

end
end T17.Exterior
