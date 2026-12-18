import T17.MapFamilies
import Mathlib.Order.Interval.Finset.Fin

/-! Interface from a contractible edge to the concrete cyclic split
    checker.  Maps may be labeled arbitrarily on the active prefix. -/
noncomputable section
open T17.Labels (Vertex edge vertex)
open Finset
open scoped Classical

namespace T17.Maps.Layers
variable {G H : AdjTable} {q : Graph} {n : ℕ}
variable {u v a b : Vertex}

def support (G : AdjTable) : Finset Vertex := univ.filter fun i => ∃ j, G i j = true

@[simp] theorem mem_support {i} : i ∈ support G ↔ ∃ j, G i j = true := by simp [support]

theorem matches_support {p : Equiv.Perm Vertex} (hp : ∀ i j, edge q i j = G (p i) (p j))
    (i : Vertex) : i ∈ support (edge q) ↔ p i ∈ support G := by
  rw [mem_support,mem_support]
  exact ⟨fun ⟨j,hj⟩ => ⟨p j,(hp i j).symm.trans hj⟩,
    fun ⟨j,hj⟩ => ⟨p.symm j,by rw [hp,p.apply_symm_apply,hj]⟩⟩

theorem Prefix.positions (h : Prefix n q) (hn : n < 17)
    (size : (support G).card = n) {p : Equiv.Perm Vertex}
    (hp : ∀ i j, edge q i j = G (p i) (p j)) (i : Vertex) :
    p i ∈ support G ↔ i.val < n := by
  have hn' : (vertex n).val = n := Nat.mod_eq_of_lt hn
  have sub : Iio (vertex n) ⊆ support (edge q) :=
    fun j hj => mem_support.mpr (h j ((Fin.lt_def.mp (mem_Iio.mp hj)).trans_eq hn'))
  have sz : (support (edge q)).card = (support G).card := by
    refine card_bij (fun i _ => p i) (fun i t => (matches_support hp i).mp t)
      (fun _ _ _ _ t => p.injective t) ?_
    intro j hj
    exact ⟨p.symm j,(matches_support hp _).mpr (by simpa using hj),p.apply_symm_apply _⟩
  have t := eq_of_subset_of_card_le sub (by rw [sz,size,Fin.card_Iio,hn'])
  rw [← matches_support hp,←t,mem_Iio,Fin.lt_def,hn']

theorem away_swap (G : AdjTable) (sym : ∀ i j, G i j = G j i)
    {x y} (hx : x ∉ support G) (hy : y ∉ support G) (i j) :
    G (Equiv.swap x y i) (Equiv.swap x y j) = G i j := by
  have h (z k) : G (Equiv.swap x y z) k = G z k := by
    have a : G x k = false := Bool.eq_false_iff.mpr fun e => hx (mem_support.mpr ⟨k,e⟩)
    have b : G y k = false := Bool.eq_false_iff.mpr fun e => hy (mem_support.mpr ⟨k,e⟩)
    by_cases h₁ : z = x
    · rw [h₁,Equiv.swap_apply_left,a,b]
    by_cases h₂ : z = y
    · rw [h₂,Equiv.swap_apply_right,a,b]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  rw [h,sym,h,sym]

theorem Prefix.rename (h : Prefix n q) (hn : n < 17) (e : Same (edge q) G)
    (size : (support G).card = n) (sym : ∀ i j, G i j = G j i)
    (hv : v ∉ support G) : ∃ p : Equiv.Perm Vertex,
    p (vertex n) = v ∧ ∀ i j, edge q i j = G (p i) (p j) := by
  obtain ⟨p,hp⟩ := e
  have t : p (vertex n) ∉ support G := by
    rw [h.positions hn size hp]
    exact not_lt.mpr (le_of_eq (Nat.mod_eq_of_lt hn).symm)
  exact ⟨p.trans (Equiv.swap (p (vertex n)) v),Equiv.swap_apply_left _ _,
    fun i j => (hp i j).trans (away_swap G sym t hv _ _).symm⟩

def merge (H : AdjTable) (u v i j : Vertex) : Bool :=
  if i = v ∨ j = v ∨ i = j then false
  else if i = u then H u j || H v j
  else if j = u then H i u || H i v
  else H i j

structure Contractible (H : AdjTable) (u v a b : Vertex) : Prop where
  sym : ∀ i j, H i j = H j i
  loop : ∀ i, H i i = false
  edge : H u v = true
  ab : a ≠ b
  common : ∀ i, H u i = true ∧ H v i = true ↔ i = a ∨ i = b
  nonedge : H a b = false
  left : ∃ i, i ≠ v ∧ H u i = true ∧ H v i = false
  right : ∃ j, j ≠ u ∧ H u j = false ∧ H v j = true
  square : ∀ i j, i ≠ v → j ≠ u →
    H u i = true → H v i = false → H u j = false → H v j = true → H i j = false

namespace Contractible
variable (h : Contractible H u v a b)
include h

theorem distinct : u ≠ v := fun e => by
  have ht := h.edge
  rw [e,h.loop] at ht
  contradiction

theorem merged_sym (i j) : merge H u v i j = merge H u v j i := by
  unfold merge
  by_cases e : i = v ∨ j = v ∨ i = j
  · rw [if_pos e,if_pos (by grind)]
  rw [if_neg e,if_neg (show ¬ (j = v ∨ i = v ∨ j = i) by grind)]
  split_ifs <;> first | rfl | grind [h.sym]

omit h in
theorem merged_deleted : v ∉ support (merge H u v) := by simp [merge]

theorem merged_neighbor {x} : merge H u v u x = true ↔
    x ≠ u ∧ x ≠ v ∧ (H u x = true ∨ H v x = true) := by
  by_cases xu : x = u
  · simp [merge,xu]
  by_cases xv : x = v
  · simp [merge,xv]
  simp [merge,h.distinct,xu,Ne.symm xu,xv]

theorem marker {x} (hx : x = a ∨ x = b) :
    x ≠ u ∧ x ≠ v ∧ H u x = true ∧ H v x = true :=
  have z := (h.common x).mpr hx
  ⟨fun e => by have := z.1; rw [e,h.loop] at this; contradiction,
    fun e => by have := z.2; rw [e,h.loop] at this; contradiction,z⟩

theorem mark_a : merge H u v u a = true :=
  let ⟨ha,hv,e,_⟩ := h.marker (Or.inl rfl : a=a ∨ a=b)
  h.merged_neighbor.mpr ⟨ha,hv,Or.inl e⟩

theorem mark_b : merge H u v u b = true :=
  let ⟨ha,hv,e,_⟩ := h.marker (Or.inr rfl : b=a ∨ b=b)
  h.merged_neighbor.mpr ⟨ha,hv,Or.inl e⟩

theorem marked_nonedge : merge H u v a b = false :=
  let ⟨au,av,_⟩ := h.marker (Or.inl rfl : a=a ∨ a=b)
  let ⟨bu,bv,_⟩ := h.marker (Or.inr rfl : b=a ∨ b=b)
  by simp [merge,au,av,bu,bv,h.ab,h.nonedge]

end Contractible
end T17.Maps.Layers

