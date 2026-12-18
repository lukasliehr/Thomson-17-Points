import T17.MapDecodeBank
import T17.MapRoots

/-! Connect the final generation bank to the exact list underlying
    all checked depth-zero calculations. -/

noncomputable section
open CAP CAP.Enum T17.Labels
namespace T17.Maps.Layers
def Bank.inRoots (b : Bank) := ∀ g ∈ b.list, Root (plain g)

theorem Bank.branchRoots {a b : Bank} {k : ℕ} (ha : a.inRoots) (hb : b.inRoots) :
    (Bank.branch k a b).inRoots := by
  intro g h
  rw [Bank.list,List.mem_append] at h
  exact h.elim (ha g) (hb g)

theorem high_row (b : Bank) (B : HighBlock) (k j : ℕ)
    (idx : highBlocks[k]? = some B) (h : B.rows[j]?.isSome = true)
    (keys : b.list.map plain =
      (List.range B.n).map (fun i => bigRow (atRow (B.rows[j]?.getD 0) i))) : b.inRoots := by
  intro g hg
  have ht : plain g ∈ b.list.map plain := List.mem_map.mpr ⟨_,hg,rfl⟩
  rw [keys] at ht
  obtain ⟨i,hi,e⟩ := List.mem_map.mp ht
  refine Or.inr ⟨B,List.mem_of_getElem? idx,B.rows[j]?.getD 0,?_,i,List.mem_range.mp hi,e.symm⟩
  cases hz : B.rows[j]? with
  | none => simp [hz] at h
  | some m => exact List.mem_of_getElem? hz

theorem price_roots {b : Bank} (keys : b.list.map plain = prices0.map Prod.fst) :
    b.inRoots := by
  intro g hg
  have t : plain g ∈ b.list.map plain := List.mem_map.mpr ⟨_,hg,rfl⟩
  rw [keys] at t
  obtain ⟨p,hp,e⟩ := List.mem_map.mp t
  exact Or.inl (Or.inr (Or.inl ⟨p,hp,e.symm⟩))

theorem image_roots {b : Bank} (keys : b.list.map plain = bij0.map Bijection.g) :
    b.inRoots := by
  intro g hg
  have t : plain g ∈ b.list.map plain := List.mem_map.mpr ⟨_,hg,rfl⟩
  rw [keys] at t
  obtain ⟨p,hp,e⟩ := List.mem_map.mp t
  exact Or.inl (Or.inr (Or.inr (Or.inl ⟨p,hp,e.symm⟩)))

theorem Bank.endpoints {b : Bank} (h : b.inRoots) :
    ∀ g ∈ b.list, ∃ t, Root t ∧ Iso g t :=
  fun g hg => ⟨plain g,h g hg,Equiv.refl _,fun i j => (plain_edge _ _ _).symm⟩

end T17.Maps.Layers

