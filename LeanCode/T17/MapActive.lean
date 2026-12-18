import T17.MapMerge

/-! Contracting an edge leaves precisely the bipartition expected by
    the certified split at its merged vertex. -/

noncomputable section
open T17.Labels (Vertex edge vertex)
open scoped Classical
namespace T17.Maps.Layers

variable {H : AdjTable} {u v a b : Vertex}

def pull (H : AdjTable) (p : Equiv.Perm Vertex) : AdjTable := fun i j => H (p i) (p j)

theorem pull_merge (H : AdjTable) (p : Equiv.Perm Vertex) (u v) :
    pull (merge H u v) p = merge (pull H p) (p.symm u) (p.symm v) := by
  funext i j
  simp [pull, merge,Equiv.eq_symm_apply,p.injective.eq_iff]

namespace Contractible
variable (h : Contractible H u v a b)
include h

theorem rename (p : Equiv.Perm Vertex) : Contractible (pull H p)
    (p.symm u) (p.symm v) (p.symm a) (p.symm b) := by
  refine ⟨fun _ _ => h.sym _ _,fun _ => h.loop _,?_,p.symm.injective.ne h.ab,
    ?_,?_,?_,?_,?_⟩
  · simp [pull,h.edge]
  · intro i;simpa [pull,Equiv.eq_symm_apply] using h.common (p i)
  · simp [pull,h.nonedge]
  · obtain ⟨i,hi,li,ri⟩ := h.left
    exact ⟨p.symm i,p.symm.injective.ne hi,by simp [pull,li],by simp [pull,ri]⟩
  · obtain ⟨j,hj,lj,rj⟩ := h.right
    exact ⟨p.symm j,p.symm.injective.ne hj,by simp [pull,lj],by simp [pull,rj]⟩
  · intro i j
    simpa [pull,Equiv.eq_symm_apply] using h.square (p i) (p j)

theorem exclusive {x} (hx : off (merge H u v) u a b x) :
    x ≠ u ∧ x ≠ v ∧ (H u x = true ∧ H v x = false ∨ H u x = false ∧ H v x = true) := by
  obtain ⟨xu,xv,t⟩ := h.merged_neighbor.mp hx.1
  have f : ¬(H u x = true ∧ H v x = true) := fun e =>
    ((h.common x).mp e).elim hx.2.1 hx.2.2
  exact ⟨xu,xv,t.elim (fun z => Or.inl ⟨z,Bool.eq_false_iff.mpr (fun b => f ⟨z,b⟩)⟩)
    (fun z => Or.inr ⟨Bool.eq_false_iff.mpr (fun a => f ⟨a,z⟩),z⟩)⟩

theorem active : ActiveCut (merge H u v) u a b (H v) := by
  refine ⟨h.mark_a,h.mark_b,h.ab,h.marked_nonedge,?_,?_,?_⟩
  · intro x y ex ey xa xb ya yb xy
    obtain ⟨xu,xv,tx⟩ := h.exclusive ⟨ex,xa,xb⟩
    obtain ⟨yu,yv,ty⟩ := h.exclusive ⟨ey,ya,yb⟩
    by_cases e : x = y
    · rw [e]
    have he : H x y = true := by simpa [merge,xv,yv,e,xu,yu] using xy
    rcases tx with ⟨l,r⟩|⟨l,r⟩ <;> rcases ty with ⟨s,t⟩|⟨s,t⟩
    · rw [r,t]
    · have := h.square x y xv yu l r s t
      simp [he] at this
    · have := h.square y x yv xu s t l r
      rw [h.sym,he] at this; contradiction
    · rw [r,t]
  · obtain ⟨j,hj,lj,rj⟩ := h.right
    have ne : j ≠ v := fun e => by rw [e,h.loop] at rj;contradiction
    have no : ¬(j = a ∨ j = b) := fun e => by
      have t := ((h.common j).mpr e).1
      rw [lj] at t;contradiction
    exact ⟨j,h.merged_neighbor.mpr ⟨hj,ne,Or.inr rj⟩,fun e => no (Or.inl e),
      fun e => no (Or.inr e),rj⟩
  · obtain ⟨j,hj,lj,rj⟩ := h.left
    have ne : j ≠ u := fun e => by rw [e,h.loop] at lj;contradiction
    have no : ¬(j = a ∨ j = b) := fun e => by
      have t := ((h.common j).mpr e).2
      rw [rj] at t;contradiction
    exact ⟨j,h.merged_neighbor.mpr ⟨ne,hj,Or.inl lj⟩,fun e => no (Or.inl e),
      fun e => no (Or.inr e),rj⟩

end Contractible
end T17.Maps.Layers

