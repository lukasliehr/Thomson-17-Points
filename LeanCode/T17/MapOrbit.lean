import T17.MapMesh

/-! Nonbacktracking orbits inside a two-regular induced subgraph. -/

noncomputable section
open T17.Labels (Vertex)
open Finset
open scoped Classical
namespace T17.Maps.Layers

variable {G : AdjTable} {s : Finset Vertex}

abbrev Dir (G : AdjTable) (s : Finset Vertex) :=
  {d : Vertex × Vertex // d.1 ∈ s ∧ d.2 ∈ s ∧ G d.1 d.2 = true}

namespace Mesh
variable (m : Mesh G)
include m

theorem distinct {x y : Vertex} (xy : G x y = true) : x ≠ y := by
  intro e
  rw [e,m.loop] at xy;contradiction

def reverse (d : Dir G s) : Dir G s :=
  ⟨(d.val.2,d.val.1),d.2.2.1,d.2.1,(m.sym _ _).trans d.2.2.2⟩

theorem advance_exists (hs : RingSet G s) (d : Dir G s) :
    ∃ e : Dir G s, e.val.1 = d.val.2 ∧ e.val.2 ≠ d.val.1 := by
  have n : ∃ z ∈ hood G d.val.2 ∩ s, z ≠ d.val.1 := by
    by_contra hn
    have sub : hood G d.val.2 ∩ s ⊆ {d.val.1} :=
      fun i hi => mem_singleton.mpr (Classical.byContradiction (fun ne => hn ⟨i,hi,ne⟩))
    have := card_le_card sub
    rw [hs.2.1 _ d.2.2.1,card_singleton] at this
    omega
  obtain ⟨z,hz,ne⟩ := n
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
  exact ⟨⟨(d.val.2,z),d.2.2.1,h₂,hood_mem.mp h₁⟩,rfl,ne⟩

def advance (hs : RingSet G s) (d : Dir G s) : Dir G s := Classical.choose (m.advance_exists hs d)

theorem adv (hs : RingSet G s) (d : Dir G s) :
    (m.advance hs d).val.1 = d.val.2 ∧ (m.advance hs d).val.2 ≠ d.val.1 :=
  Classical.choose_spec (m.advance_exists hs d)

theorem inverse (hs : RingSet G s) (d e : Dir G s)
    (h : m.advance hs e = m.reverse d) : e = m.reverse (m.advance hs d) := by
  have h₁ := m.adv hs e
  rw [h] at h₁
  change d.val.2 = e.val.2 ∧ d.val.1 ≠ e.val.1 at h₁
  have h₂ := m.adv hs d
  let z := (m.advance hs d).val.2
  have he : ({d.val.1,z} : Finset Vertex) = hood G d.val.2 ∩ s := by
    apply eq_of_subset_of_card_le
    · intro j hj
      rcases mem_insert.mp hj with hj|hj
      · rw [hj];exact mem_inter.mpr ⟨hood_mem.mpr ((m.sym _ _).trans d.2.2.2),d.2.1⟩
      · rw [mem_singleton.mp hj,← h₂.1]
        exact mem_inter.mpr ⟨hood_mem.mpr (m.advance hs d).2.2.2,(m.advance hs d).2.2.1⟩
    · rw [hs.2.1 _ d.2.2.1]
      have ne : d.val.1 ≠ z := Ne.symm h₂.2
      simp [ne]
  have hm : e.val.1 ∈ hood G d.val.2 ∩ s := by
    rw [h₁.1]
    exact mem_inter.mpr ⟨hood_mem.mpr ((m.sym _ _).trans e.2.2.2),e.2.1⟩
  rw [← he,mem_insert,mem_singleton] at hm
  exact Subtype.ext (Prod.ext (hm.resolve_left h₁.2.symm) (h₁.1.symm.trans h₂.1.symm))

theorem no_reverse (hs : RingSet G s) (d : Dir G s) (n : ℕ) :
    (m.advance hs)^[n] d ≠ m.reverse d := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    rintro e
    cases n with
    | zero =>
      exact m.distinct d.2.2.2 (congrArg (fun z : Dir G s => z.val.1) e)
    | succ n =>
      cases n with
      | zero =>
        exact (m.adv hs d).2 (congrArg (fun z : Dir G s => z.val.2) e)
      | succ n =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply] at e
        exact ih n (by omega) (m.advance hs d) (m.inverse hs _ _ e)

theorem periodic (hs : RingSet G s) :
    ∃ d : Dir G s, ∃ n : ℕ, 0 < n ∧ (m.advance hs)^[n] d = d := by
  obtain ⟨x,hx⟩ := hs.1
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (hood G x ∩ s).card by rw [hs.2.1 _ hx];decide)
  let d : Dir G s := ⟨(x,y),hx,(mem_inter.mp hy).2,hood_mem.mp (mem_inter.mp hy).1⟩
  let f (n : ℕ) := (m.advance hs)^[n] d
  obtain ⟨i,j,hij,ne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    by_contra h
    exact not_injective_infinite_finite f (fun i j e => Classical.byContradiction (fun ne => h ⟨i,j,e,ne⟩))
  have loop {a b : ℕ} (lt : a < b) (e : f b = f a) : (m.advance hs)^[b-a] (f a) = f a := by
    unfold f
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel lt.le]
    exact e
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨_,_,Nat.sub_pos_of_lt h,loop h hij.symm⟩
  · exact ⟨_,_,Nat.sub_pos_of_lt h,loop h hij⟩

end Mesh
end T17.Maps.Layers

