import T17.MapWalkSprint
import T17.MapWalkPrime

/-! Equivalent traversal with serialized pass data and the prefilled blocked mask. -/
noncomputable section
namespace T17.Maps.Walk

def racer (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (Prune.sprint (feed J) k C (Prune.prior C) 1) 0)

theorem racer_eq (k : ℕ) (C : Cell) (J : Journal) : racer k C J = prime k C J := by
  rw [racer,Prune.sprint_eq,prime,cheap_exact]

theorem racer_ok {k : ℕ} {C : Cell} {J : Journal} (h : racer k C J = true) :
    LocalDone k C := prime_ok ((racer_eq _ _ _).symm.trans h)

end T17.Maps.Walk
#print axioms T17.Maps.Walk.racer_ok
