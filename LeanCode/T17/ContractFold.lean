import T17.MapContract

/-! An induced cycle in the quotient graph separates the two sides.
Expand the merged vertex into one or two of its original endpoints.
Only the case of two exclusive neighbors needs the two-vertex expansion. -/
noncomputable section
namespace T17.Maps.Layers.Contractible
open T17.Labels (Vertex)
open Finset
open scoped Classical
variable {G : AdjTable} {u v a b i j : Vertex} {S T : Finset Vertex}
variable (h : Contractible G u v a b)
include h

theorem same_fiber (he : fold u v i = fold u v j) :
    i = j ∨ G i j = true :=
  if hi : i = v then
    if hj : j = v then Or.inl (hi.trans hj.symm)
    else
      have h1 : u = j := by simpa [fold,hi,hj] using he
      Or.inr (by rw [hi,← h1,h.sym]; exact h.edge)
  else if hj : j = v then
    have h1 : i = u := by simpa [fold,hi,hj] using he
    Or.inr (by rw [hj,h1]; exact h.edge)
  else Or.inl (by simpa [fold,hi,hj] using he)

def core (G : AdjTable) (u v : Vertex) (S : Finset Vertex) :=
  (support G).filter fun i => fold u v i ∉ S

theorem core_conn (hc : Linked (merge G u v) (support (merge G u v) \ S)) :
    Linked G (core G u v S) :=
  fun P cl x hx px y hy =>
    let R := fun i => ∀ j ∈ core G u v S, fold u v j = i → P j
    have here : R (fold u v x) :=
      fun j hj he => (h.same_fiber he.symm).elim (fun e => e ▸ px)
        (fun e => cl _ _ hx hj e px)
    have inside : ∀ i ∈ core G u v S, fold u v i ∈ support (merge G u v) \ S :=
      fun _ h₁ => mem_sdiff.mpr
        ⟨h.subset_fold (mem_filter.mp h₁).1, (mem_filter.mp h₁).2⟩
    have hcR : ClosedOn (merge G u v) (support (merge G u v) \ S) R :=
      fun i j hi hj ij hiR k hk he =>
        let ⟨x,y,e,hx,hy⟩ := h.pull_edge ij
        have hx' : x ∈ core G u v S :=
          mem_filter.mpr ⟨mem_support.mpr ⟨_,e⟩,hx.symm ▸ (mem_sdiff.mp hi).2⟩
        have hy' : y ∈ core G u v S :=
          mem_filter.mpr ⟨mem_support.mpr ⟨_,(h.sym _ _).trans e⟩,hy.symm ▸ (mem_sdiff.mp hj).2⟩
        have py := cl _ _ hx' hy' e (hiR _ hx' hx)
        (h.same_fiber (hy.trans he.symm)).elim (fun eq => eq ▸ py)
          (fun ey => cl _ _ hy' hk ey py)
    hc _ hcR _ (inside _ hx) here _ (inside _ hy) _ hy rfl

theorem extend_core (hc : Linked (merge G u v) (support (merge G u v) \ S))
    (hr : ∀ i ∈ T, fold u v i ∈ S)
    (near : ∀ i ∈ support G \ T, ∃ j ∈ core G u v S, i = j ∨ G i j = true) :
    Linked G (support G \ T) :=
  fun P cl x hx px y hy =>
    have sub : core G u v S ⊆ support G \ T :=
      fun i hi => mem_sdiff.mpr ⟨(mem_filter.mp hi).1, fun he => (mem_filter.mp hi).2 (hr i he)⟩
    let ⟨i,hi,hxi⟩ := near x hx
    let ⟨j,hj,hyj⟩ := near y hy
    have pi := hxi.elim (fun e => e ▸ px) (fun e => cl _ _ hx (sub hi) e px)
    have pj := h.core_conn hc P (fun _ _ f g => cl _ _ (sub f) (sub g)) _ hi pi _ hj
    hyj.elim (fun e => e.symm ▸ pj) (fun e => cl _ _ (sub hj) hy ((h.sym _ _).trans e) pj)

end T17.Maps.Layers.Contractible

