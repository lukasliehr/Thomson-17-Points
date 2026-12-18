import T17.MapStack

/-! Conditions on a pure graph that are used in finding the next
    contractible edge.  The vertex set is the support inside Fin 17. -/

noncomputable section
open T17.Labels (Vertex)
open T17.Drawing Finset
open scoped Classical
namespace T17.Maps.Layers

def hood (G : AdjTable) (i : Vertex) : Finset Vertex := univ.filter fun j => G i j = true
@[simp] theorem hood_mem {G : AdjTable} {i j} : j ∈ hood G i ↔ G i j = true := by simp [hood]

def ClosedOn (G : AdjTable) (s : Finset Vertex) (P : Vertex → Prop) : Prop :=
  ∀ x y, x ∈ s → y ∈ s → G x y = true → P x → P y

def Linked (G : AdjTable) (s : Finset Vertex) : Prop :=
  ∀ P, ClosedOn G s P → ∀ x ∈ s, P x → ∀ y ∈ s, P y

def RingSet (G : AdjTable) (s : Finset Vertex) : Prop :=
  s.Nonempty ∧ (∀ i ∈ s, (hood G i ∩ s).card = 2) ∧
    ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, G i j = true → G j k = true → G k i = false

def Separates (G : AdjTable) : Prop :=
  ∀ s, RingSet G s → ¬Linked G (support G \ s)

structure Mesh (G : AdjTable) : Prop where
  sym : ∀ i j, G i j = G j i
  loop : ∀ i, G i i = false
  min : ∀ i ∈ support G, 4 ≤ (hood G i).card
  adj : ∀ i j, G i j = true → (hood G i ∩ hood G j).card = 2
  link : ∀ i, Linked G (hood G i)

@[simp] theorem relation_hood (T : Atlas) (i) : hood (relation T) i = T.nbr i := by
  ext j; simp [relation]

@[simp] theorem relation_edge {T : Atlas} {i j} : relation T i j = true ↔ T.edge i j :=
  decide_eq_true_iff

theorem relation_support {T : Atlas} (h : T.Regular) : support (relation T) = univ := by
  refine eq_univ_of_forall (fun i => mem_support.mpr ?_)
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (h.degree i))
  exact ⟨j,relation_edge.mpr (Atlas.mem_nbr.mp hj)⟩

theorem full_common {T : Atlas} (h : T.Regular) (hp : T.Pure) {i j}
    (e : T.edge i j) : (T.nbr i ∩ T.nbr j).card = 2 := by
  obtain ⟨a,ta⟩ := hp _ _ e
  obtain ⟨b,tb⟩ := hp _ _ (h.rev e)
  have ne : a ≠ b := by
    intro f
    subst b
    exact ta.a.not_rev h tb.c
  have eq : T.nbr i ∩ T.nbr j = {a,b} := by
    ext k
    rw [mem_inter,Atlas.mem_nbr,Atlas.mem_nbr,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hk,hl⟩
      rcases h.clique i j k e hl (h.rev hk) with t|t
      · exact Or.inl (t.a.next.symm.trans ta.a.next)
      · exact Or.inr (t.b.next.symm.trans tb.a.next)
    · rintro (rfl|rfl)
      · exact ⟨h.rev ta.c.edge,ta.b.edge⟩
      · exact ⟨tb.b.edge,h.rev tb.c.edge⟩
  simp [eq,ne]

theorem relation_mesh {T : Atlas} (h : T.Regular) (hp : T.Pure) : Mesh (relation T) := by
  refine ⟨fun i j => ?_,fun i => ?_,fun i _ => ?_,fun i j e => ?_,fun i => ?_⟩
  · exact Bool.eq_iff_iff.mpr (by simp only [relation_edge]; exact ⟨h.rev,h.rev⟩)
  · exact Bool.eq_false_iff.mpr fun e => h.ne (relation_edge.mp e) rfl
  · rw [relation_hood];exact h.degree i
  · rw [relation_hood,relation_hood];exact full_common h hp (relation_edge.mp e)
  · rw [relation_hood]
    intro P f x hx px y hy
    refine h.cycle i P ?_ x (h.rev (Atlas.mem_nbr.mp hx)) px y (h.rev (Atlas.mem_nbr.mp hy))
    intro a e pa
    obtain ⟨b,t⟩ := hp _ _ e
    rw [t.a.next]
    exact f a b (Atlas.mem_nbr.mpr (h.rev e)) (Atlas.mem_nbr.mpr t.b.edge)
      (relation_edge.mpr (h.rev t.c.edge)) pa

end T17.Maps.Layers

