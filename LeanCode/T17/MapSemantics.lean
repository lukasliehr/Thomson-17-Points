import T17.MapTraversal
import T17.MapCompletion
import T17.LabelsSound

/-! Transfer the graph6 tests to the spherical map. -/

noncomputable section
open CAP.Enum T17.Labels T17.Drawing Finset
open scoped Classical
namespace T17.Maps

def Reads (A : Atlas) (g : Graph) (p : Equiv.Perm Vertex) : Prop :=
  ∀ i j, edge g i j = true ↔ A.edge (p i) (p j)

def Records (A : Atlas) (p : Equiv.Perm Vertex) (m : Marks) : Prop :=
  ∀ z ∈ m, ∃ u v, A.Box (p z.1) u (p z.2) v

variable {A : Atlas} {g : Graph} {p : Equiv.Perm Vertex}
variable {x u y v : Label} {i j : Vertex} {c : Candidate} {m : Marks}

theorem Reads.degree (h : Reads A g p) (i : Vertex) : Rank.degree g i = A.degree (p i) := by
  change sumV (fun t => (edge g i t).toNat) = _
  rw [sumV_eq]
  calc
    _ = ∑ t, if A.edge (p i) (p t) then 1 else 0 := by
      exact sum_congr rfl fun t _ => by by_cases e : edge g i t = true <;> simp [← h i t,e]
    _ = _ := by
      rw [Equiv.sum_comp p (fun t => if A.edge (p i) t then (1:ℕ) else 0),sum_boole]
      rfl

theorem Reads.common (h : Reads A g p) (i j : Vertex) :
    Rank.common g i j = (A.nbr (p i) ∩ A.nbr (p j)).card := by
  change sumV (fun t => (edge g i t && edge g j t).toNat) = _
  rw [sumV_eq]
  let P := fun t => A.edge (p i) t ∧ A.edge (p j) t
  calc
    _ = ∑ t, if P (p t) then 1 else 0 := sum_congr rfl (fun t _ => by
      have eq : P (p t) ↔ (edge g i t && edge g j t) = true := by simp [P,← h i t,← h j t]
      simp only [eq]; cases (edge g i t && edge g j t) <;> rfl)
    _ = _ := by
      rw [Equiv.sum_comp p (fun t => if P t then (1:ℕ) else 0),sum_boole,Nat.cast_id]
      exact congrArg card (by ext t; simp [P])

theorem Reads.cost (h : Reads A g p) (e : Pair) :
    Maps.cost g e = A.score (p e.1) (p e.2) := by
  have ht (i : Vertex) : neighborCost g i = A.penalty (p i) := by
    rw [neighborCost,sumV_eq,Atlas.penalty,Atlas.nbr,sum_filter]
    rw [← Equiv.sum_comp p (fun t => if A.edge (p i) t then
      2 ^ (4 * (A.degree t - 4)) else (0:ℕ))]
    exact sum_congr rfl fun t _ => by simp only [h.degree,← h i t]
  simp only [Maps.cost,Atlas.score,h.degree,ht]

theorem Reads.budget (h : Reads A g p) {n : ℕ} (he : A.Envelope n) :
    fitsBudget g n = true := by
  have n4 : sumV (fun i => (Rank.degree g i == 4).toNat) =
      (univ.filter (fun i => A.degree i = 4)).card := by
    rw [sumV_eq]
    have eq (i) : (Rank.degree g i == 4).toNat = if A.degree (p i) = 4 then 1 else 0 := by
      rw [← h.degree]; by_cases e : Rank.degree g i = 4 <;> simp [e]
    simp_rw [eq]
    rw [Equiv.sum_comp p (fun t => if A.degree t = 4 then (1:ℕ) else 0),sum_boole,Nat.cast_id]
  have ns : sumV (fun i => Rank.degree g i - 6) = A.surplus := by
    rw [sumV_eq,Atlas.surplus]
    simp_rw [h.degree]
    exact Equiv.sum_comp p (fun t => A.degree t - 6)
  rw [fitsBudget,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq,n4,ns]
  exact he.2

theorem allowed_of_card (ha : A.Regular) (b : A.Box x u y v)
    (he : (A.nbr x ∩ A.nbr y).card = 2) : A.Allowed x u y v := by
  have huv := (b.dist ha).2.2.2.2.1
  have sub : ({u,v} : Finset Label) ⊆ A.nbr x ∩ A.nbr y := by
    intro i hi
    rcases mem_insert.mp hi with t|t
    · exact t.symm ▸ mem_inter.mpr ⟨Atlas.mem_nbr.mpr b.a.edge,Atlas.mem_nbr.mpr (ha.rev b.b.edge)⟩
    · rw [mem_singleton] at t
      exact t.symm ▸ mem_inter.mpr ⟨Atlas.mem_nbr.mpr (ha.rev b.d.edge),Atlas.mem_nbr.mpr b.c.edge⟩
  have eq := eq_of_subset_of_card_le sub (by simp [he,huv])
  refine ⟨b,fun i xi yi => ?_⟩
  have hii : i ∈ A.nbr x ∩ A.nbr y := mem_inter.mpr ⟨Atlas.mem_nbr.mpr xi,Atlas.mem_nbr.mpr yi⟩
  simpa only [← eq,mem_insert,mem_singleton] using hii

theorem Reads.selected (h : Reads A g p) {del : Pair} (ha : A.Regular)
    (hm : A.Least (p del.1) (p del.2)) (hr : Records A p m) :
    allList (keeps g del) m = true := by
  refine (allList_iff _ _).mpr (fun e he => ?_)
  obtain ⟨u,v,hb⟩ := hr e he
  unfold keeps
  split
  · rfl
  · rename_i falseGuard
    have heq : Rank.common g e.1 e.2 = 2 := by
      by_contra z
      simp [z] at falseGuard
    rw [h.common] at heq
    rw [Nat.ble_eq,h.cost,h.cost]
    exact hm _ _ _ _ (allowed_of_card ha hb heq)

theorem prev_box (s : A.Cut x u y v) {a b c d : Label}
    (q : (A.split x u y v).Box a b c d) : A.Box a b c d := by
  have take {i j k l} (z : (A.split x u y v).Box i j k l) : A.Arc i j k := by
    have hn : ¬(Atlas.Side x u y v i j ∨ Atlas.Diagonal x y i j) := fun h =>
      let ⟨_,t⟩ := s.covered h; z.not_tri s.regular t
    have he : A.edge i j := Or.resolve_right z.a.edge (fun e => hn (Or.inr e))
    exact ⟨he,(s.away he (fun e => hn (Or.inl e))).symm.trans z.a.next⟩
  exact ⟨take q,take q.rot,take q.rot.rot,take q.rot.rot.rot⟩

end T17.Maps

