import T17.MapSemantics

/-! Match reverse steps to the analytic completion.  Marked quadrilaterals
    persist, so a strict cheaper option may never prune the analytic path. -/
noncomputable section
open CAP.Enum T17.Labels T17.Drawing Finset
open scoped Classical
namespace T17.Maps

variable {A : Atlas} {g : Graph} {p : Equiv.Perm Vertex}
variable {x u y v : Label} {i j : Vertex} {c : Candidate} {m : Marks}

def Ends (p : Equiv.Perm Vertex) (e : Pair) (x y : Label) :=
  (p e.1 = x ∧ p e.2 = y) ∨ (p e.1 = y ∧ p e.2 = x)

theorem ends_of_joins {e : Pair} (he : joins e (p.symm x) (p.symm y) = true) : Ends p e x y := by
  rcases (joins_iff _ _ _).mp he with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨by simp [a],by simp [b]⟩
  · exact Or.inr ⟨by simp [a],by simp [b]⟩

theorem Ends.iff_joins {e : Pair} (he : Ends p e x y) (i j : Vertex) :
    joins e i j = true ↔ Atlas.Diagonal x y (p i) (p j) := by
  rw [joins_iff]
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [Atlas.Diagonal,p.injective.eq_iff,eq_comm,and_comm,or_comm]

theorem need_split (s : A.Cut x u y v) (h : Reads (A.split x u y v) g p) :
    needs g (p.symm x) (p.symm y) = true := by
  obtain ⟨he,hx,hy,ec,_⟩ := s.can_delete
  have uv := (s.old.dist s.reg).2.2.2.2.1
  simp only [needs,Bool.and_eq_true,h (p.symm x) (p.symm y),Nat.ble_eq,beq_iff_eq,h.degree,h.common,
    p.apply_symm_apply,ec]
  exact ⟨⟨⟨he,hx⟩,hy⟩,by simp [uv]⟩

theorem alt_ends (s : A.Cut x u y v) (h : Reads (A.split x u y v) g p)
    (del : Ends p c.del x y) (twoOk : two g c = true) : Ends p c.alt u v := by
  let B := A.split x u y v
  have ec : B.nbr (p c.del.1) ∩ B.nbr (p c.del.2) = {u,v} := by
    have ht : B.nbr x ∩ B.nbr y = {u,v} := s.can_delete.2.2.2.1
    rcases del with ⟨f,g⟩|⟨f,g⟩
    · rw [f,g,ht]
    · rw [f,g,inter_comm,ht]
  have mem (z : Label) (hz : z ∈ ({u,v} : Finset Label)) : p c.alt.1 = z ∨ p c.alt.2 = z := by
    rw [← ec,mem_inter,Atlas.mem_nbr,Atlas.mem_nbr] at hz
    have t := eq_of_beq (allV_sound twoOk (p.symm z))
    have a : edge g c.del.1 (p.symm z) = true := (h _ _).mpr (by simpa using hz.1)
    have b : edge g c.del.2 (p.symm z) = true := (h _ _).mpr (by simpa using hz.2)
    have pz : p.symm z = c.alt.1 ∨ p.symm z = c.alt.2 := by
      simpa [a,b] using t.symm
    rcases pz with e|e
    · exact Or.inl (by rw [← e,p.apply_symm_apply])
    · exact Or.inr (by rw [← e,p.apply_symm_apply])
  have eu := mem u (by simp)
  have ev := mem v (by simp)
  have ne := (s.old.dist s.reg).2.2.2.2.1
  rcases eu with a|a <;> rcases ev with b|b
  · exact False.elim (ne (a.symm.trans b))
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨b,a⟩
  · exact False.elim (ne (a.symm.trans b))

theorem step_down (s : A.Cut x u y v) (h : Reads (A.split x u y v) g p)
    (del : Ends p c.del x y) (hr : removes g c = true) : Reads A c.child p := by
  intro i j
  have ne : (!joins c.del i j) = true ↔ ¬ Atlas.Diagonal x y (p i) (p j) := by
    simp [← del.iff_joins]
  rw [eq_of_beq (allPairs_sound hr i j),Bool.and_eq_true,h,ne]
  change (A.edge (p i) (p j) ∨ Atlas.Diagonal x y (p i) (p j)) ∧
    ¬ Atlas.Diagonal x y (p i) (p j) ↔ _
  exact ⟨fun e => e.1.resolve_right e.2, fun e => ⟨Or.inl e,s.not_diag e⟩⟩

theorem carry_marks (s : A.Cut x u y v) (hm : Records (A.split x u y v) p m)
    (del : Ends p c.del x y) (alt : Ends p c.alt u v) : Records A p (c.extend m) := by
  intro z hz
  simp only [Candidate.extend,List.mem_cons] at hz
  rcases hz with rfl|rfl|hz
  · rcases del with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]; exact ⟨_,_,s.old⟩
    · rw [a,b]; exact ⟨_,_,s.old.rot.rot⟩
  · rcases alt with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]; exact ⟨_,_,s.old.rot⟩
    · rw [a,b]; exact ⟨_,_,s.old.rot.rot.rot⟩
  · obtain ⟨_,_,q⟩ := hm z hz
    exact ⟨_,_,prev_box s q⟩

theorem symm_score (A : Atlas) (x y : Label) : A.score x y = A.score y x := by
  unfold Atlas.score; ring

theorem Ends.least {e : Pair} (he : Ends p e x y) (hm : A.Least x y) : A.Least (p e.1) (p e.2) := by
  rcases he with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]; exact hm
  · rw [a,b]
    exact fun i j k l h => (symm_score _ _ _).le.trans (hm i j k l h)

end T17.Maps

