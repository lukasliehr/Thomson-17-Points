import T17.MapWalkInit
import T17.MapRoots

/-! Proof batches. Each set bit leaves the row available for later work.
A clear bit must have a complete reverse obstruction proof. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels
namespace T17.Maps.Walk

def openRow (w m : ℕ) (g : Graph) : Prop :=
  ∃ i, slot 1 m i = 1 ∧ g = bigRow (atRow w i)

def veto (n w z : ℕ) := allBelow (fun i =>
    Nat.beq (slot 1 z i) 1 || impossible (bigRow (atRow w i))) n

def Allows (B : HighBlock) (marks : List ℕ) (g : Graph) : Prop :=
  ∃ i, i < B.rows.length ∧ openRow (B.rows.getD i 0) (marks.getD i 0) g

def Served (b : HighBlock) (marks : List ℕ) : Prop :=
  ∀ i, i < b.rows.length → veto b.n (b.rows.getD i 0) (marks.getD i 0) = true

theorem confined {g : Graph} {B : HighBlock} {marks : List ℕ} (h : Served B marks)
    (hg : B.contains g) (hi : impossible g = false) : Allows B marks g := by
  obtain ⟨w,hw,j,hj,rfl⟩ := hg
  exact
    let ⟨i,hb,he⟩ := List.mem_iff_getElem.mp hw
    have e : B.rows.getD i 0 = w := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb]; exact he
    have h' := (allBelow_iff _ _).mp (h i hb) j hj
    ⟨i,hb,j,Nat.eq_of_beq_eq_true (by simpa only [e,hi,Bool.or_false] using h'),
      by rw [e]⟩

end T17.Maps.Walk
