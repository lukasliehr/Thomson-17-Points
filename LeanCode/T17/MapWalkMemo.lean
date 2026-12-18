import T17.MapWalkBetween
import T17.MapWalkOrbit
import T17.MapWalkFamilyRate

/-! A closed search branch can serve in a different triangulation.
Check all adjacency, outstanding marks, and the upper mask of its stored
cell. The current graph receives its own terminal comparison. -/
noncomputable section
open CAP T17.Drawing T17.Labels T17.Screen5
namespace T17.Maps.Walk
variable {k : ℕ} {C D : Cell} {w : Code} {P : Catalog} {J : Journal}

def memoTest (P : Catalog) (C D : Cell) (w : Code) (J : Journal) :=
  between C D w && !(Nat.beq (leafCheck (Hybrid.readJournal P J) C.state 1) 0)

theorem memo_ok (h : memoTest P C D w J = true) (reuse : LocalBy (keysOf P.packets) k D) :
    LocalBy (keysOf P.packets) k C := by
  obtain ⟨hb,hu⟩ := Bool.and_eq_true_iff.mp h
  intro T p hc A n hk hn path he hex
  obtain ⟨q,r⟩ := hex
  cases n with
  | zero =>
    cases path with
    | start =>
      have now : leafCheck (Hybrid.readJournal P J) C.state 1 ≠ 0 := fun e => by rw [e] at hu; contradiction
      exact ⟨q,r,CurrentBy.ofHandles (Hybrid.read_ok P J) now _ _ _ hc r he⟩
  | succ n =>
    obtain ⟨B,x,u,y,v,hB,s,_,b⟩ := peel path
    have ht : T.Regular := hB.symm ▸ s.regular
    obtain ⟨σ,hh⟩ := On.between hc ht hb
    obtain ⟨q',r',res⟩ := reuse T (σ.trans p) hh A _ hk hn path he
      (read_exists (as_graph s.reg (σ.trans p)) b)
    exact ⟨q,r,verdict_rename res (relabel_pair σ r r')⟩

end T17.Maps.Walk
#print axioms T17.Maps.Walk.memo_ok
