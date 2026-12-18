import T17.FacesWitness

/-! A20. Exact counts for the exposed faces in the showcase. -/

open scoped RealInnerProductSpace Classical
namespace T17
open Pentagon

theorem faces_card_two {h : ℝ} (hh : Height h) :
    (faces h).filter (fun s => s.card = 2) = edges :=
  Finset.ext fun _ => Finset.mem_filter.trans
    ⟨fun ⟨hf,hc⟩ =>
       let ⟨_,ht,hs⟩ := covered hh hf
       sides_in ht hs hc,
     fun he => ⟨expose_edge hh he,full_edge _ he⟩⟩

theorem faces_card_three {h : ℝ} (hh : Height h) :
    (faces h).filter (fun s => s.card = 3) = triangles :=
  Finset.ext fun s => Finset.mem_filter.trans
    ⟨fun ⟨hf,hc⟩ =>
       let ⟨t,ht,hs⟩ := covered hh hf
       have e := Finset.eq_of_subset_of_card_le hs (by rw [hc,full_triangle _ ht])
       e.symm ▸ ht,
     fun ht => ⟨expose_triangle hh ht,full_triangle _ ht⟩⟩

/-- The last assertion of the showcase, with just its height bracket as input. -/
theorem exposed_faces {h : ℝ} (lo : H < h) (hi : h < H + 3 / 10^107) :
    ((faces h).filter fun s => s.card = 2).card = 45 ∧
    ((faces h).filter fun s => s.card = 3).card = 30 ∧
    ∀ s ∈ faces h, s.card ≤ 3 :=
  have hh := Height.of_bracket lo hi
  ⟨by rw [faces_card_two hh,edges_card],
   by rw [faces_card_three hh,triangles_card],
   fun _ hf =>
     let ⟨_,ht,hs⟩ := covered hh hf
     (Finset.card_le_card hs).trans_eq (full_triangle _ ht)⟩

end T17
#print axioms T17.exposed_faces

