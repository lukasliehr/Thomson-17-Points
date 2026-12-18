import T17.MapWalkByList
import T17.MapWalkDirectPrice

/-! Direct Beneš matching and simultaneous price comparisons on the selected
catalog. Drop the extra branch work when an interval of degrees is empty. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}

open T17.Screen5
variable {C : Cell} {P : Catalog} {J : Journal}

def sideDecision (P : Catalog) (S : State) (w : ℕ) :=
  let k := Nat.land w 3
  Direct.choose (Nat.blt k 3) (Direct.bill S k)
    (Direct.choose (Nat.beq (Nat.land w 7) 7) (cutPass S.M (readCut (Nat.shiftRight w 3)))
      (fastImage P S.M (Nat.land (Nat.shiftRight w 3) 4194303) (Nat.shiftRight w 25)))

def rate (P : Catalog) (J : Journal) : Finish :=
  fun S t => frcN (Direct.scan J (Nat.sub t 1)) fun w =>
    pickN (sideDecision P S w) (Nat.add t 1) 0

theorem rate_eq (P : Catalog) (J : Journal) : rate P J = Hybrid.readJournal P J := by
  funext S t
  simp only [rate,Hybrid.readJournal,sideDecision,Hybrid.node,Direct.bill_eq]

def budgetReplay (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (Hybrid.run (rate P J) k C (Prune.prior C) 1) 0)

theorem budgetReplay_ok (h : budgetReplay P k C J = true) :
    LocalBy (keysOf P.packets) k C := by
  rw [budgetReplay,rate_eq] at h
  exact replayBy_ok h

def budgetJoin (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) (xs : List Pair) :=
  !(Nat.beq (leafCheck (rate P J) C.state 1) 0) && includes C k xs

theorem budgetJoin_ok {xs : List Pair} (h : budgetJoin P k C J xs = true)
    (hxs : ListBy (keysOf P.packets) k C xs) : LocalBy (keysOf P.packets) (k+1) C := by
  rw [budgetJoin,rate_eq] at h
  exact joinBy_ok h hxs

end T17.Maps.Walk
#print axioms T17.Maps.Walk.budgetReplay_ok
