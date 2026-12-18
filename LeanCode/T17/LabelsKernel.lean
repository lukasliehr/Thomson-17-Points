import CAP.Enum.ListSound
import Mathlib.Logic.Equiv.Defs

/-! Graph6 adjacency and checked finite permutations for Section 12. -/
namespace T17.Labels

open CAP.Enum
noncomputable section

abbrev Vertex := Fin 17
abbrev Pair := Vertex × Vertex

def vertex (n : Nat) : Vertex := ⟨n % 17, Nat.mod_lt _ (by decide)⟩

def allV (test : Vertex → Bool) : Bool :=
  allBelow (fun i => test (vertex i)) 17

theorem allV_sound {f : Vertex → Bool} (h : allV f = true) (i : Vertex) : f i = true := by
  simpa [vertex, Nat.mod_eq_of_lt i.isLt] using (allBelow_iff _ _).mp h i.val i.isLt

def allPairs (test : Vertex → Vertex → Bool) : Bool := allV fun i => allV (test i)

theorem allPairs_sound {f : Vertex → Vertex → Bool} (h : allPairs f = true)
    (i j : Vertex) : f i j = true := allV_sound (allV_sound h i) j

/-- For i < j the graph6 bit is at position i+j(j−1)/2, counted from the left.
There are 136 bits and two trailing zeros. -/
def upper (g i j : Nat) : Bool :=
  Nat.beq (Nat.land 1 (Nat.shiftRight g (137 - (i + j * (j - 1) / 2)))) 1

def edge (g : Nat) (i j : Vertex) : Bool :=
  if Nat.blt i.val j.val then upper g i.val j.val else
    Nat.blt j.val i.val && upper g j.val i.val

def joins (e : Pair) (i j : Vertex) : Bool :=
  ((e.1 == i) && (e.2 == j)) || ((e.1 == j) && (e.2 == i))

def digit (w : Nat) (i : Vertex) : Nat := Nat.land 31 (Nat.shiftRight w (5 * i.val))

def applyCode (w : Nat) (i : Vertex) : Vertex := vertex (digit w i)

structure Code where
  fwd : Nat
  rev : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def Code.fn (p : Code) := applyCode p.fwd

def Code.valid (p : Code) : Bool :=
  allV fun i =>
    (Nat.blt (digit p.fwd i) 17 && Nat.blt (digit p.rev i) 17) &&
    ((applyCode p.rev (p.fn i) == i) && (p.fn (applyCode p.rev i) == i))

def Code.perm (p : Code) (h : p.valid = true) : Vertex ≃ Vertex where
  toFun := p.fn
  invFun := applyCode p.rev
  left_inv i := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (allV_sound h i)).2).1
  right_inv i := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (allV_sound h i)).2).2

/-- A source entry in Diagonals/boxes.json. The reordering of the ring labels
is `move`, while `toMarked` acts on the original graph6 vertices. -/
structure Event where
  added : Pair
  original : Pair
  move : Code
  toMarked : Nat
  vertical : Bool
  image : Nat

structure Row where
  graph : Nat
  labels : Code
  additions : Nat
  events : List Event

def representative (v : Bool) : Pair := if v then (0,1) else (2,3)

end
end T17.Labels

