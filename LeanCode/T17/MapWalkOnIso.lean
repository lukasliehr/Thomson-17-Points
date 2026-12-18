import T17.MapWalkBy

/-! Equivariance of the reverse state under permutations of its
    actual adjacency matrix preserving each recorded unordered pair.
    The stored masks, degree words and first marked pair are unchanged. -/
noncomputable section
open T17.Drawing T17.Labels CAP Finset
namespace T17.Maps.Walk
variable {C : Cell} {A : Atlas} {p : Equiv.Perm Vertex}

theorem On.renameBy (h : On C A p) (σ : Equiv.Perm Vertex)
    (he : ∀ i j, C.state.M.testBit (addr (σ i) (σ j)) = C.state.M.testBit (addr i j))
    (hl : ∀ z ∈ C.marks, (σ z.1=z.1 ∧ σ z.2=z.2) ∨ (σ z.1=z.2 ∧ σ z.2=z.1)) :
    On C A (σ.trans p) := by
  have key (i j) : A.edge ((σ.trans p) i) ((σ.trans p) j) ↔ A.edge (p i) (p j) := by
    rw [Equiv.trans_apply,Equiv.trans_apply,← h.grid.read,← h.grid.read,he]
  have hd (i) : A.degree (p i) = A.degree ((σ.trans p) i) := by
    let q := (p.symm.trans σ).trans p
    have ql (j) : A.edge (p i) j ↔ A.edge ((σ.trans p) i) (q j) := by
      simpa [q] using (key i (p.symm j)).symm
    refine card_bij (s := A.nbr (p i)) (t := A.nbr ((σ.trans p) i)) (fun j _ => q j)
      (fun j hj => Atlas.mem_nbr.mpr ((ql j).mp (Atlas.mem_nbr.mp hj)))
      (fun _ _ _ _ e => q.injective e) ?_
    intro j hj
    obtain ⟨k,rfl⟩ := q.surjective j
    exact ⟨k,Atlas.mem_nbr.mpr ((ql k).mpr (Atlas.mem_nbr.mp hj)),rfl⟩
  have ha : At A (σ.trans p) C.state.M :=
    ⟨fun i j => (h.grid.read i j).trans (key i j).symm⟩
  have ht : TrueAt C.state A (σ.trans p) :=
    ⟨ha,h.grid.packed.trans (packSum_congr _ _ fun _ _ => hd _),
      h.grid.population,h.grid.count,h.grid.excess⟩
  refine ⟨⟨ht,fun i j hij e => h.grid.marks i j hij ((key i j).mp e)⟩,?_,?_,?_⟩
  · rw [h.sums,matrix_form,matrix_form]
    exact sum_congr rfl fun i _ => congrArg (· * cross i) (hd i)
  · intro z hz
    obtain ⟨u,v,q⟩ := h.record z hz
    simp only [Equiv.trans_apply]
    rcases hl z hz with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b];exact ⟨u,v,q⟩
    · rw [a,b];exact ⟨v,u,q.rot.rot⟩
  · have hh := h.head
    cases e : C.marks with
    | nil => trivial
    | cons z zs =>
      have hz := hl z (by simp [e])
      rw [e,List.head?_cons] at hh
      obtain ⟨u,v,q⟩ := hh
      change ∃ u v, A.Allowed (p (σ z.1)) u (p (σ z.2)) v
      rcases hz with ⟨a,b⟩|⟨a,b⟩
      · rw [a,b];exact ⟨u,v,q⟩
      · rw [a,b]
        exact ⟨v,u,q.box.rot.rot,fun k x y => (q.exact_two k y x).symm⟩

end T17.Maps.Walk
#print axioms T17.Maps.Walk.On.renameBy

