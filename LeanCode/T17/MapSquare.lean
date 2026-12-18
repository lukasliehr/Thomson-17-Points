import T17.MapOutside

/-! A four-cycle in a triangulated map. -/
noncomputable section
open T17.Labels (Vertex)
open Finset
open scoped Classical
namespace T17.Maps.Layers

variable {G : AdjTable} {x y z w : Vertex}

structure Square (G : AdjTable) (x y z w : Vertex) : Prop where
  a : G x y = true
  b : G y z = true
  c : G z w = true
  d : G w x = true
  ac : G x z = false
  bd : G y w = false
  xz : x ≠ z
  yw : y ≠ w

def four (x y z w : Vertex) : Finset Vertex := {x,y,z,w}

namespace Square
variable (q : Square G x y z w)
include q

theorem rot (m : Mesh G) : Square G y z w x :=
  ⟨q.b,q.c,q.d,q.a,q.bd,(m.sym _ _).trans q.ac,q.yw,q.xz.symm⟩

theorem rotate_set : four x y z w = four y z w x := by
  ext i; simp [four,or_assoc,or_comm,or_left_comm]

theorem size (m : Mesh G) : (four x y z w).card = 4 := by
  simp [four,m.distinct q.a,m.distinct q.b,m.distinct q.c,(m.distinct q.d).symm,q.xz,q.yw]

theorem inside (m : Mesh G) : hood G x ∩ four x y z w = {y,w} := by
  ext i
  simp only [mem_inter,hood_mem,four,mem_insert,mem_singleton]
  exact ⟨fun ⟨e,t⟩ => by
    rcases t with f|f|f|f
    · exact False.elim (m.distinct e f.symm)
    · exact Or.inl f
    · rw [f,q.ac] at e; contradiction
    · exact Or.inr f,
    fun e => by rcases e with rfl|rfl <;> simp [q.a,m.rev q.d]⟩

theorem neighbors (m : Mesh G) : (hood G x ∩ four x y z w).card = 2 := by
  rw [q.inside m];simp [q.yw]

theorem none (m : Mesh G) {i j : Vertex} (hi : i ∈ four x y z w) (hj : j ∈ four x y z w)
    (ix : G i x = true) (xj : G x j = true) : G j i = false := by
  have a := mem_inter.mpr ⟨hood_mem.mpr (m.rev ix),hi⟩
  have b := mem_inter.mpr ⟨hood_mem.mpr xj,hj⟩
  rw [q.inside m,mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first
    | exact m.loop _
    | exact q.bd
    | exact (m.sym _ _).trans q.bd

theorem ring (m : Mesh G) : RingSet G (four x y z w) := by
  have h (a b c d : Vertex) (t : Square G a b c d) (i : Vertex) (hi : i ∈ four a b c d) :
      (hood G i ∩ four a b c d).card = 2 ∧
        ∀ j ∈ four a b c d, ∀ k ∈ four a b c d, G j i = true → G i k = true → G k j = false := by
    simp only [four,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨t.neighbors m,fun _ h₁ _ h₂ => t.none m h₁ h₂⟩
    · rw [t.rotate_set]
      exact ⟨(t.rot m).neighbors m,fun _ h₁ _ h₂ => (t.rot m).none m h₁ h₂⟩
    · rw [t.rotate_set,(t.rot m).rotate_set]
      exact ⟨((t.rot m).rot m).neighbors m,fun _ h₁ _ h₂ => ((t.rot m).rot m).none m h₁ h₂⟩
    · rw [t.rotate_set,(t.rot m).rotate_set,((t.rot m).rot m).rotate_set]
      have r := ((t.rot m).rot m).rot m
      exact ⟨r.neighbors m,fun _ h₁ _ h₂ => r.none m h₁ h₂⟩
  exact ⟨⟨x, by simp [four]⟩, fun i hi => (h _ _ _ _ q i hi).1,
    fun j hj i hi k hk => (h _ _ _ _ q i hi).2 _ hj _ hk⟩

theorem conn (_m : Mesh G) : Linked G (four x y z w) := by
  intro P cl i hi pi j hj
  have a := cl x y (by simp [four]) (by simp [four]) q.a
  have b := cl y z (by simp [four]) (by simp [four]) q.b
  have c := cl z w (by simp [four]) (by simp [four]) q.c
  have d := cl w x (by simp [four]) (by simp [four]) q.d
  simp only [four,mem_insert,mem_singleton] at hi hj
  have px : P x := by
    rcases hi with rfl|rfl|rfl|rfl
    · exact pi
    · exact d (c (b pi))
    · exact d (c pi)
    · exact d pi
  rcases hj with rfl|rfl|rfl|rfl
  · exact px
  · exact a px
  · exact b (a px)
  · exact c (b (a px))

theorem split_at (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G) :
    ∃ P, ClosedOn G (support G \ four x y z w) P ∧
      ∃ i ∈ hood G x \ four x y z w, ∃ j ∈ hood G x \ four x y z w, P i ∧ ¬P j := by
  have hn := sep _ (q.ring m)
  unfold Linked at hn
  push Not at hn
  obtain ⟨P,cl,i,hi,pi,j,hj,pj⟩ := hn
  have cl' : ClosedOn G (support G \ four x y z w) (fun k => ¬P k) :=
    fun a b ha hb e np bp => np (cl _ _ hb ha (m.rev e) bp)
  have t (Q : Vertex → Prop) (h : ClosedOn G (support G \ four x y z w) Q)
      (k) (hk : k ∈ support G \ four x y z w) (n : ¬Q k) :
      ∃ i ∈ hood G x \ four x y z w, ¬ Q i := by
    by_contra he
    have e : Mesh.OutsideOn G (four x y z w) Q x :=
      fun y xy hy => Classical.byContradiction fun ny =>
        he ⟨y,mem_sdiff.mpr ⟨hood_mem.mpr xy,hy⟩,ny⟩
    exact n (m.reach_out (q.ring m) (q.conn m) sup (by simp [four]) h e k hk)
  obtain ⟨a,ha,pa⟩ := t _ cl' i hi (not_not.mpr pi)
  obtain ⟨b,hb,pb⟩ := t _ cl j hj pj
  exact ⟨P,cl,a,ha,b,hb,not_not.mp pa,pb⟩

end Square
end T17.Maps.Layers

