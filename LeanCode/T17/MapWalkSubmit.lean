import T17.MapWalkTree
import T17.MapPriceGate
import T17.MapWalkImage

/-! The complete terminal interface for nested reverse-search certificates. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


def solveNode (S : State) (w : ℕ) :=
  let k := Nat.land w 3
  if Nat.blt k 3 then priceMask S k
  else if Nat.beq (Nat.land w 7) 7 then cutPass S.M (readCut (Nat.shiftRight w 3))
  else fastImage fullIndex S.M (Nat.land (Nat.shiftRight w 3) 4194303) (Nat.shiftRight w 25)

def feed (J : Journal) : Finish :=
  fun S t => if solveNode S (J.lookup (Nat.sub t 1)) then Nat.add t 1 else 0

theorem feed_ok (J : Journal) : Handles (feed J) allFront := by
  intro A p S q hs read env t h
  unfold feed at h
  split at h
  · rename_i a
    unfold solveNode at a
    dsimp only at a
    split at a
    · exact Or.inr (Or.inl (priceMask_ok hs read env a))
    · split at a
      · exact Or.inr (Or.inr (Or.inl (cutPass_ok hs.toAt read a)))
      · have z := fastImage_ok hs.toAt read a
        rw [index_correct] at z
        exact Or.inr (Or.inr (Or.inr z))
  · exact (h rfl).elim

def confirm (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (dash (feed J) k C 1) 0)

theorem confirm_ok {C : Cell} {J : Journal} (h : confirm k C J = true) : Solved k C :=
  Solved.whole (feed_ok J) (fun e => by rw [confirm,e] at h;contradiction)

def splitOK (k : ℕ) (C : Cell) (J : Journal) (xs : List Pair) :=
  !(Nat.beq (leafCheck (feed J) C.state 1) 0) && includes C k xs

theorem split_ok {C : Cell} {J : Journal} {xs : List Pair}
    (h : splitOK k C J xs = true) (kds : Listed k C xs) : Solved (k+1) C := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact Solved.branch (feed_ok J) (fun e => by rw [e] at a;contradiction) b kds

def bulk (rows : List (Graph × Journal)) := allList (fun p => confirm 6 (rootCell p.1) p.2) rows

theorem bulk_ok {rows : List (Graph × Journal)} (h : bulk rows = true) :
    ∀ q ∈ rows, Covered q.1 := fun _ hm =>
      (confirm_ok ((allList_iff _ _).mp h _ hm)).covers

theorem from_replays {roots : Graph → Prop} (h : ∀ g, roots g → Covered g) :
    Reaches roots allFront := h

end T17.Maps.Walk
#print axioms T17.Maps.Walk.bulk_ok
#print axioms T17.Maps.Walk.split_ok
