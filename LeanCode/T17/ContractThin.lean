import T17.ContractTransfer

/-! Transport of the cycle if at most one of the identified endpoints
is needed in the preimage. -/
namespace T17.Maps.Layers
open T17.Labels (Vertex)
open Finset
open scoped Classical
variable {G H : AdjTable} {u v a b i j : Vertex} {S T : Finset Vertex}

theorem RingSet.rename (hs : RingSet H S) (σ : Equiv.Perm Vertex)
    (he : ∀ i ∈ S, ∀ j ∈ S, G (σ i) (σ j) = H i j) : RingSet G (S.image σ) := by
  refine ⟨hs.1.image _, ?_, ?_⟩
  · exact fun y hy =>
      let ⟨i,hi,e⟩ := mem_image.mp hy
      have hi' : (hood G (σ i) ∩ S.image σ).card = 2 := by
        rw [hood_card, sum_image σ.injective.injOn]
        exact (sum_congr rfl (fun j hj => congrArg Bool.toNat (he i hi j hj))).trans
          ((hood_card H i S).symm.trans (hs.2.1 i hi))
      e ▸ hi'
  · intro i hi j hj k hk
    exact
      let ⟨x,hx,ex⟩ := mem_image.mp hi
      let ⟨y,hy,ey⟩ := mem_image.mp hj
      let ⟨z,hz,ez⟩ := mem_image.mp hk
      by rw [← ex,← ey,← ez,he _ hx _ hy,he _ hy _ hz,he _ hz _ hx]; exact hs.2.2 x hx y hy z hz

namespace Contractible
variable (h : Contractible G u v a b)
include h

theorem thin (m : Mesh G) (sep : Separates G) (hs : RingSet (merge G u v) S)
    (σ : Equiv.Perm Vertex) (he : σ u = u ∨ σ u = v)
    (fixed : ∀ i ∈ S, i ≠ u → σ i = i)
    (sel : u ∈ S → ∀ y ∈ S, y ≠ u → merge G u v u y = true → G (σ u) y = true) :
    ¬ Linked (merge G u v) (support (merge G u v) \ S) :=
  have nv := h.v_notin hs
  have nonv : ∀ y ∈ S, y ≠ v := fun _ hy e => nv (e ▸ hy)
  have keep (hu : u ∈ S) (y) (hy : y ∈ S) :
      G (σ u) (σ y) = merge G u v u y := by
    by_cases e : y = u
    · simp only [e, h.loop, merge, or_true, if_true]
    · rw [fixed y hy e]
      exact Bool.eq_iff_iff.mpr
        ⟨fun hσ => h.merged_neighbor.mpr ⟨e,nonv y hy,
          he.elim (fun k => Or.inl (k ▸ hσ)) (fun k => Or.inr (k ▸ hσ))⟩,sel hu y hy e⟩
  have e (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      G (σ i) (σ j) = merge G u v i j :=
    if ei : i = u then by subst i; exact keep hi _ hj
    else if ej : j = u then by subst j; rw [h.sym,h.merged_sym]; exact keep hj _ hi
    else by rw [fixed _ hi ei, fixed _ hj ej, h.merge_off ei (nonv _ hi) ej (nonv _ hj)]
  have img : ∀ i ∈ S.image σ, fold u v i ∈ S := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact if xu : x = u then
      have hu : u ∈ S := xu ▸ hx
      he.elim (fun es => by simp only [xu,es,fold,if_neg h.distinct,hu])
        (fun es => by simp [xu,es,fold,hu])
    else by simpa only [fixed x hx xu, fold,if_neg (nonv x hx)] using hx
  have rest : ∀ i ∈ S, i ≠ u → i ∈ S.image σ :=
    fun i hi hu => mem_image.mpr ⟨i,hi,fixed i hi hu⟩
  h.transfer m sep hs (hs.rename σ e) img rest

end Contractible
end T17.Maps.Layers

