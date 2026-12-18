import T17.MapWalkBy
import T17.MapWalkBounded
import T17.MapWalkDirectFeed

/-! A cursor for a selectable target catalog. All non-target terminal verdicts
are independent of the catalog, and every target checks the full matrix. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}

open T17.Screen5
namespace Hybrid
open Prune Direct

variable {C : Cell} {t : ℕ} {f : Finish} {P : Catalog} {J : Journal} {ts : List Graph}

def node (P : Catalog) (S : State) (w : ℕ) :=
  let k := Nat.land w 3
  choose (Nat.blt k 3) (priceMask S k)
    (choose (Nat.beq (Nat.land w 7) 7) (cutPass S.M (readCut (Nat.shiftRight w 3)))
      (fastImage P S.M (Nat.land (Nat.shiftRight w 3) 4194303) (Nat.shiftRight w 25)))

def readJournal (P : Catalog) (J : Journal) : Finish :=
  fun S t => frcN (Direct.scan J (Nat.sub t 1)) fun w =>
    pickN (node P S w) (Nat.add t 1) 0

theorem read_ok (P : Catalog) (J : Journal) : Handles (readJournal P J) (keysOf P.packets) := by
  intro A p S q hs read env t h
  rw [readJournal,force_once,pickN_eq] at h
  split at h
  · rename_i a
    simp only [node,choose_eq] at a
    split at a
    · exact Or.inr (Or.inl (priceMask_ok hs read env a))
    · split at a
      · exact Or.inr (Or.inr (Or.inl (cutPass_ok hs.toAt read a)))
      · exact Or.inr (Or.inr (Or.inr (fastImage_ok hs.toAt read a)))
  · exact (h rfl).elim

def run (f : Finish) : ℕ → Cell → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Cell → ℕ → ℕ → ℕ)
    (fun C _ t => leafCheck f C.state t)
    (fun k rec C w t =>
      let a := leafCheck f C.state t
      pickN (canGrow C (k+1))
        (Direct.fold (Direct.branch rec k C w) 45 (omitBits (dashKeys C (k+1)) w) a) a)

theorem run_eq (f : Finish) (k : ℕ) : run f k = boundedRun f k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    exact
      have ex : run f (n+1) = fun C w t =>
          pickN (canGrow C (n+1))
            (Direct.fold (Direct.branch (run f n) n C w) 45
              (omitBits (dashKeys C (n+1)) w) (leafCheck f C.state t))
            (leafCheck f C.state t) := rfl
      ex.trans (by
        rw [ih,Direct.fold_eq]
        have e (C : Cell) (w : ℕ) :
            Direct.branch (boundedRun f n) n C w = fun i j u =>
              let d := C.state.drop i j
              pickN (cheapAdmit d (i,j) C.marks n)
                (boundedRun f n (stride C i j) (Nat.lor w (blocked d i j)) u) u :=
          funext fun i => funext fun j => funext fun u => Direct.branch_eq _ _ _ _ i j u
        simp only [e]
        rfl)

def check (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (run (Direct.pricedOne J) k C (prior C) 1) 0)

theorem check_ok (h : check k C J = true) : LocalDone k C := by
  rw [check,Direct.pricedOne_eq,run_eq] at h
  exact bounded_ok h

end Hybrid
theorem hybrid_ok {k : ℕ} {C : Cell} {J : Journal} (h : Hybrid.check k C J = true) :
    LocalDone k C := Hybrid.check_ok h
end T17.Maps.Walk
#print axioms T17.Maps.Walk.hybrid_ok
