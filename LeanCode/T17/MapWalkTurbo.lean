import T17.MapWalkFamilyRate
import T17.MapWalkDirectGate

/-! The family traversal and cursor admit a direct two-plane implementation
of the neighbour priorities. All equality proofs are independent of the
chosen catalogue, root, and journal. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels T17.Screen5 Finset
namespace T17.Maps.Walk
open Prune

def turboRun (f : Finish) : ℕ → Cell → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Cell → ℕ → ℕ → ℕ)
    (fun C _ t => leafCheck f C.state t)
    (fun k rec C w t =>
      let a := leafCheck f C.state t
      pickN (canGrow C (k+1))
        (Direct.fold (Direct.nextBranch rec k C w) 45 (omitBits (dashKeys C (k+1)) w) a) a)

theorem turboRun_eq (f : Finish) : turboRun f = Hybrid.run f := by
  simp only [turboRun,Direct.nextBranch_eq,Hybrid.run]

def turboReplay (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (turboRun (rate P J) k C (prior C) 1) 0)

theorem turboReplay_eq (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) :
    turboReplay P k C J = budgetReplay P k C J := by
  simp only [turboReplay,turboRun_eq,budgetReplay]

theorem turboReplay_ok {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : turboReplay P k C J = true) :
    LocalBy (keysOf P.packets) k C := budgetReplay_ok ((turboReplay_eq P k C J).symm.trans h)

end T17.Maps.Walk
#print axioms T17.Maps.Walk.turboReplay_ok
