import T17.MapParity
import T17.MapWinding

/-! Triangular links are induced cycles of length at least four.
    A square that is not induced can never obstruct contraction. -/
noncomputable section
open T17.Labels (Vertex)
open Finset
open scoped Classical
namespace T17.Maps.Layers
variable {G : AdjTable} {i j k u v a b : Vertex}

abbrev TriFree (G : AdjTable) (S : Finset Vertex) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, G i j = true → G j k = true → G k i = false

theorem pair_of_card {s : Finset Vertex} (h : s.card = 2) (ha : a ∈ s) (hb : b ∈ s)
    (ne : a ≠ b) : s = {a,b} :=
  (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [h,ne])).symm

namespace Mesh
variable (m : Mesh G)
include m

theorem rev {i j} (e : G i j = true) : G j i = true := (m.sym _ _).trans e

theorem vertex (e : G i j = true) : i ∈ support G := mem_support.mpr ⟨j,e⟩

theorem extension (ij : G i j = true)
    (ik : G i k = true) (jk : G j k = true) (it : G i u = true)
    (jt : G j u = true) (kt : k ≠ u) :
    hood G i ∩ hood G j = {k,u} :=
  pair_of_card (m.adj i j ij) (mem_inter.mpr ⟨hood_mem.mpr ik,hood_mem.mpr jk⟩)
    (mem_inter.mpr ⟨hood_mem.mpr it,hood_mem.mpr jt⟩) kt

theorem hood_free (x) : TriFree G (hood G x) := by
  intro i xi j xj k xk ij jk
  apply Bool.eq_false_iff.mpr
  intro ki
  have ij' := m.distinct ij
  have jk' := m.distinct jk
  have ki' := m.distinct ki
  have ex := m.extension (hood_mem.mp xi) (hood_mem.mp xj) ij
      (hood_mem.mp xk) (m.rev ki) jk'
  have ey := m.extension (hood_mem.mp xj) (hood_mem.mp xk) jk
      (hood_mem.mp xi) (m.rev ij) ki'
  have ez := m.extension (hood_mem.mp xk) (hood_mem.mp xi) ki
      (hood_mem.mp xj) (m.rev jk) ij'
  have cl : ClosedOn G (hood G x) (· ∈ ({i,j,k} : Finset Vertex)) := by
    intro a b _ xb ab ha
    have h : b ∈ hood G x ∩ hood G a := mem_inter.mpr ⟨xb,hood_mem.mpr ab⟩
    simp only [mem_insert,mem_singleton] at ha ⊢
    rcases ha with rfl|rfl|rfl
    · rw [ex,mem_insert,mem_singleton] at h;exact Or.inr h
    · rw [ey,mem_insert,mem_singleton] at h;exact h.elim (fun e => Or.inr (Or.inr e)) Or.inl
    · rw [ez,mem_insert,mem_singleton] at h;exact h.imp_right Or.inl
  have sub : hood G x ⊆ {i,j,k} := fun b hb => m.link x _ cl i xi (by simp) b hb
  have eq : ({i,j,k} : Finset Vertex).card = 3 := by simp [ij',jk',ki'.symm]
  have := (m.min _ (m.vertex (hood_mem.mp xi))).trans (card_le_card sub)
  omega

theorem exclusive_exists (uv : G u v = true) :
    ∃ i, i ≠ v ∧ G u i = true ∧ G v i = false := by
  by_contra hn
  have sub : hood G u ⊆ insert v (hood G u ∩ hood G v) := by
    intro i hi
    apply mem_insert.mpr
    by_cases h : i = v
    · exact Or.inl h
    exact Or.inr (mem_inter.mpr ⟨hi,hood_mem.mpr (Bool.eq_true_of_not_eq_false
      (fun e => hn ⟨i,h,hood_mem.mp hi,e⟩))⟩)
  have t := (m.min _ (m.vertex uv)).trans ((card_le_card sub).trans (card_insert_le _ _))
  rw [m.adj _ _ uv] at t
  omega

def Good (G : AdjTable) (u v : Vertex) : Prop := G u v = true ∧
  ∀ i j, i ≠ v → j ≠ u →
    G u i = true → G v i = false → G u j = false → G v j = true → G i j = false

theorem contract_of_good (e : Good G u v) : ∃ a b, Contractible G u v a b := by
  obtain ⟨a,b,ne,he⟩ := card_eq_two.mp (m.adj _ _ e.1)
  have eq (i) : G u i = true ∧ G v i = true ↔ i = a ∨ i = b := by
    have ht : i ∈ hood G u ∩ hood G v ↔ i = a ∨ i = b := by rw [he,mem_insert,mem_singleton]
    simpa only [mem_inter,hood_mem] using ht
  obtain ⟨x,xu,vx,ux⟩ := m.exclusive_exists (m.rev e.1)
  have t := (eq b).mpr (Or.inr rfl)
  have k := (eq a).mpr (Or.inl rfl)
  exact ⟨a,b,m.sym,m.loop,e.1,ne,eq,
    m.hood_free u b (hood_mem.mpr t.1) v (hood_mem.mpr e.1)
      a (hood_mem.mpr k.1) (m.rev t.2) k.2,
    m.exclusive_exists e.1,⟨x,xu,ux,vx⟩,e.2⟩

end Mesh
end T17.Maps.Layers

