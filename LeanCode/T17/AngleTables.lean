import T17.AngleLaws

/-! Kernel verification of all contraction tables with Lean4CAP's E5 enumerator. -/
namespace T17.Angle
open CAP.Enum

def X (a b i j : Nat) : Nat := Nat.land 63 (Nat.shiftRight (rawX a b) (6*(32*i+j)))
def Y (a b j k : Nat) : Nat := Nat.land 63 (Nat.shiftRight (rawY a b) (6*(32*j+k)))
def W (a b i j : Nat) : Nat := Nat.land 127 (Nat.shiftRight (rawW a b) (7*(32*i+j)))

def safe (a b i j : Nat) : Prop :=
  X a b i j ≤ 32 ∧
  (X a b i j = 0 ∨ clears (min (unum a i) (unum b j)) (max (unum a i) (unum b j))
    (gnum 2 (X a b i j)) (law (W a b i j))) ∧
  (i = 31 ∨ X a b i j ≤ X a b (i+1) j) ∧
  Y a b j i ≤ 32 ∧
  (Y a b j i = 32 ∨ i < X a b (Y a b j i) j) ∧
  X a b i j = X b a j i

instance (a b i j : Nat) : Decidable (safe a b i j) := by
  unfold safe
  infer_instance

noncomputable def tableOK (a b : Nat) : Bool :=
  allBelow (fun i => allBelow (fun j => decide (safe a b i j)) 32) 32

set_option maxRecDepth 4000
set_option maxHeartbeats 8000000

theorem all_tables :
    allBelow (fun a => allBelow (fun b => tableOK a b) 2) 2 = true :=
  by decide +kernel

theorem safe_of_lt {a b i j : Nat} (ha : a < 2) (hb : b < 2) (hi : i < 32) (hj : j < 32) :
    safe a b i j :=
  of_decide_eq_true ((allBelow_iff _ _).mp ((allBelow_iff _ _).mp ((allBelow_iff _ _).mp
    ((allBelow_iff _ _).mp all_tables a ha) b hb) i hi) j hj)

end T17.Angle

#print axioms T17.Angle.safe_of_lt
