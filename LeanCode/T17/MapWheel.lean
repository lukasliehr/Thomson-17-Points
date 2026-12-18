import T17.MapThree

/-! The wheel obstruction for completion by diagonals. -/

noncomputable section
open T17.Counts Finset
namespace T17.Drawing
variable {E F : Type} {Y : Config} {M : Map E F} {x u y v z : Label}

theorem Triangle.turn (ht : Triangle M x u y) : Triangle M u y x :=
  let ⟨d,a,b,c,e⟩ := ht
  ⟨M.step d,b,c,by rw [e,a],congrArg M.step e⟩

theorem Quad.not_triangle (q : Quad M x u y v) (h : Contacts Y M) :
    ¬ Triangle M x u z := by
  obtain ⟨d,a,b,_,_,eq⟩ := q
  rintro ⟨e,a',b',_,eq'⟩
  have de := h.simple d e (a.trans a'.symm)
    (by rw [← M.step_src,← M.step_src e,b,b'])
  subst e
  rw [eq'] at eq
  exact h.no_loop d (congrArg M.src eq)

theorem Corner.next_target (hc : Corner M x u y) (h : Contacts Y M) (d : Dart E)
    (hd : M.src d = u) : target M d = x ↔ target M (rotate M d) = y := by
  obtain ⟨e,he,hx,hy⟩ := corner_iff.mp hc
  constructor
  · intro a
    have de := h.simple d e (hd.trans he.symm) (a.trans hx.symm)
    exact de.symm ▸ hy
  · intro a
    have de := h.simple (rotate M d) (rotate M e) (by rw [rotate_src,rotate_src,hd,he])
      (a.trans hy.symm)
    have t := congrArg rev (M.step.injective de)
    simp only [rev_rev] at t
    exact t.symm ▸ hx

variable [Fintype E]

theorem Quad.opposite_ne (q : Quad M x u y v) (h : Contacts Y M)
    (hd : Degrees Y) : y ≠ x :=
  let ⟨d,a,_,b,_,_⟩ := q
  fun eq => h.no_return hd d (b.trans (eq.trans a.symm))

theorem no_three_corners (h : Contacts Y M) (hd : Degrees Y)
    (c₁ : Corner M x u y) (c₂ : Corner M y u z) (c₃ : Corner M z u x) : False := by
  obtain ⟨d,hd',hx,_⟩ := corner_iff.mp c₁
  have sub : neighbors Y u ⊆ {x,y,z} := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := (h.edges _ _).mp hw
    obtain ⟨n,hn⟩ := M.src_cycle d e (hd'.trans he.symm)
    have loop (m : ℕ) : M.src ((rotate M)^[m] d) = u ∧
        target M ((rotate M)^[m] d) ∈ ({x,y,z} : Finset Label) := by
      induction m with
      | zero => exact ⟨hd', by simpa only [Function.iterate_zero_apply,hx] using
          (mem_insert_self x ({y,z} : Finset Label))⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨(rotate_src _ _).trans ih.1,?_⟩
        have hj := ih.2
        simp only [mem_insert,mem_singleton] at hj ⊢
        rcases hj with e|e|e
        · exact Or.inr (Or.inl ((c₁.next_target h _ ih.1).mp e))
        · exact Or.inr (Or.inr ((c₂.next_target h _ ih.1).mp e))
        · exact Or.inl ((c₃.next_target h _ ih.1).mp e)
    rw [← hn]
    exact (loop n).2
  have ht' : ({y,z} : Finset Label).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have ht : ({x,y,z} : Finset Label).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ht' 1)
  have h4 := (hd.lower u).trans ((card_le_card sub).trans ht)
  omega

theorem Quad.no_wheel (q : Quad M x u y v) (h : Contacts Y M)
    (hd : Degrees Y) (fac : Facial Y M) (xz : Adj Y x z) (uz : Adj Y u z) (yz : Adj Y y z) :
    False :=
  have e₁ := fac x u z (q.corner.adj h).1 uz (h.reverse xz)
  have e₂ := fac u y z (q.corner.adj h).2 yz (h.reverse uz)
  have t₁ := e₁.resolve_left (q.not_triangle h)
  have t₂ := e₂.resolve_left (q.turn.not_triangle h)
  no_three_corners h hd q.corner t₂.turn.corner t₁.corner

end T17.Drawing

