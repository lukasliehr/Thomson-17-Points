import CAP.Enum.ListSound

/-! The three spans needed by the 345 opposite-pair incidences.
Span 0 is a compulsory radial edge, 1 is an added radial edge, and 2
is the opposite nonedge with exactly one common neighbour. -/
namespace T17.Links
open CAP.Enum

def lo (s : Nat) : Int := if s == 2 then -782200 else 330000

def hi (s : Nat) : Int := if s == 0 then 734000 else if s == 1 then 650000 else 250000

def chordLo (s : Nat) : Nat :=
  if s == 0 then 729383301 else if s == 1 then 836660026 else 1224744871

def chordHi (s : Nat) : Nat := if s == 2 then 1887961865 else 1157583691

def D : Nat := 32 * 10^9

def cut (span k : Nat) : Nat := chordLo span * (32-k) + chordHi span * k

def gridOK (s : Nat) : Bool :=
  let x := (2000000 - 2 * hi s) * 10^12
  let y := (2000000 - 2 * lo s) * 10^12
  let a := (chordLo s : Int)
  let b := (chordHi s : Int)
  decide (a ^ 2 ≤ x ∧ x < (a+1) ^ 2 ∧ (b-1) ^ 2 ≤ y ∧ y < b ^ 2 ∧ 0 < a ∧ a < b)

theorem gridChecked : allBelow gridOK 3 = true := by decide +kernel

theorem grid_bounds {s : Nat} (hs : s < 3) :
    (chordLo s : Int) ^ 2 ≤ (2000000 - 2 * hi s) * 10^12 ∧
    (2000000 - 2 * hi s) * 10^12 < (chordLo s + 1 : Int) ^ 2 ∧
    (chordHi s - 1 : Int) ^ 2 ≤ (2000000 - 2 * lo s) * 10^12 ∧
    (2000000 - 2 * lo s) * 10^12 < (chordHi s : Int) ^ 2 ∧
    (0 : Int) < chordLo s ∧ (chordLo s : Int) < chordHi s :=
  of_decide_eq_true ((allBelow_iff _ _).mp gridChecked s hs)

end T17.Links

