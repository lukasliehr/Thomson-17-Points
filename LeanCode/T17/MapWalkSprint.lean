import T17.MapWalkFastFold
import T17.MapWalkPurge

/-! Same reverse traversal and marker semantics as Prune.go, evaluated
through direct recursors and the verified short-priority test. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
namespace T17.Maps.Walk
namespace Prune

def sprint (f : Finish) : ℕ → Cell → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Cell → ℕ → ℕ → ℕ)
    (fun C _ t => leafCheck f C.state t)
    (fun k rec C w t =>
      fastFold (fun i j u =>
        let d := C.state.drop i j
        pickN (cheapAdmit d (i,j) C.marks k)
          (rec (stride C i j) (Nat.lor w (blocked d i j)) u) u)
        45 (omitBits (dashKeys C (k+1)) w) (leafCheck f C.state t))

theorem sprint_eq (f : Finish) (k : ℕ) : sprint f k = go leanAdmit f k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    exact
      have ex : sprint f (n+1) = fun C w t =>
        fastFold (fun i j u =>
          let d := C.state.drop i j
          pickN (cheapAdmit d (i,j) C.marks n)
            (sprint f n (stride C i j) (Nat.lor w (blocked d i j)) u) u)
          45 (omitBits (dashKeys C (n+1)) w) (leafCheck f C.state t) := rfl
      ex.trans (by simp only [pickN_eq,cheapAdmit_eq,ih,fastFold_eq]; rfl)


end Prune

def fastPurge (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (Prune.sprint (feed J) k C 0 1) 0)

theorem fastPurge_ok {k : ℕ} {C : Cell} {J : Journal} (h : fastPurge k C J = true) :
    LocalDone k C :=
  purge_ok (by simpa only [fastPurge,Prune.sprint_eq] using! h)

end T17.Maps.Walk
#print axioms T17.Maps.Walk.fastPurge_ok
