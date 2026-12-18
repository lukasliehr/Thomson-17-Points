import T17.MapAtlas

/-! A12. Admissible diagonals for every intermediate map. -/

noncomputable section
open Finset
open scoped Classical
namespace T17.Drawing.Atlas

variable {A : Atlas} {x u y v a b w : Label}

theorem Box.no_apex (q : A.Box x u y v) (h : A.Regular)
    (xa : A.edge x a) (ua : A.edge u a) (ya : A.edge y a) : False :=
  have t₁ := (h.clique _ _ _ q.a.edge ua (h.rev xa)).resolve_left (q.not_tri h)
  have t₂ := (h.clique _ _ _ q.b.edge ya (h.rev ua)).resolve_left (q.rot.not_tri h)
  have hs : ({x,y,a} : Finset Label).card ≤ 3 :=
    have ht : ({y,a} : Finset Label).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    (card_insert_le _ _).trans (Nat.add_le_add_right ht 1)
  h.no_small u _ hs (by simp) q.a.edge (by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl <;> simp [q.a.next,t₁.a.next,t₂.b.next])

theorem trace_at (h : A.Regular) (p : Label → Label → ℝ)
    (turn : ∀ i j, A.edge i j → p i j = p j (A.turn i j))
    (w : Label) (s : Label → ℝ)
    (jump : ∀ i, A.edge i w → p w i - p i w = s i - s (A.turn i w))
    (hwx : A.edge w x) (hwy : A.edge w y) : p w x - s x = p w y - s y := by
  refine h.cycle w (fun i => p w x - s x = p w i - s i) ?_ x (h.rev hwx) rfl y (h.rev hwy)
  intro i hi e
  linarith [jump i hi, turn i w hi]

def Avoids (x u y a w : Label) : Prop := w ≠ x ∧ w ≠ u ∧ w ≠ y ∧ w ≠ a

def circuit (x u y a : Label) : Route := [(x,u),(u,y),(y,a),(a,x)]

theorem no_flux (x u y a i : Label) : flux (circuit x u y a) i = 0 := by
  simp [flux,circuit]

theorem outer_wind (ho : Avoids x u y a w) (i : Label) : wind (circuit x u y a) w i = 0 := by
  simp [wind,circuit,mark,hit,Ne.symm ho.1,Ne.symm ho.2.1,Ne.symm ho.2.2.1,Ne.symm ho.2.2.2]

theorem Box.no_cross (q : A.Box x u y v) (h : A.Sphere)
    (xa : A.edge x a) (ya : A.edge y a) (au : a ≠ u) (av : a ≠ v)
    (ub : A.edge u b) (vb : A.edge v b) (bx : b ≠ x) (by' : b ≠ y) : False := by
  have ne : b ≠ a := fun e => q.no_apex h.toRegular xa (e ▸ ub) ya
  have vo : Avoids x u y a v :=
    ⟨h.ne q.d.edge,(q.dist h.toRegular).2.2.2.2.1.symm,(h.ne q.c.edge).symm,av.symm⟩
  have bo : Avoids x u y a b := ⟨bx,(h.ne ub).symm,by',ne⟩
  have fit : A.Fits (circuit x u y a) := by
    intro i hi
    simp [circuit] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact q.a.edge
    · exact q.b.edge
    · exact ya
    · exact h.rev xa
  obtain ⟨p,hp⟩ := h.fill _ fit (no_flux _ _ _ _)
  have t (i j) (e : A.edge i j) := (hp i j e).1
  have out {w} (o : Avoids x u y a w) (i j) (ei : A.edge w i) (ej : A.edge w j) :
      p w i = p w j := by
    simpa using trace_at h.toRegular p t w (fun _ => 0)
      (fun k ek => ((hp _ _ (h.rev ek)).2.trans (outer_wind o k)).trans (sub_zero _).symm) ei ej
  have bu := (hp _ _ (h.rev ub)).2.trans (outer_wind bo _)
  have bv := (hp _ _ (h.rev vb)).2.trans (outer_wind bo _)
  have eq (i) (e : A.edge i u) : p u i - p i u = hit i y - hit (A.turn i u) y := by
    have f : A.turn i u = y ↔ x = i := ⟨fun hi => h.inj q.a.edge e (q.a.next.trans hi.symm),
      fun hi => hi ▸ q.a.next⟩
    rw [(hp _ _ (h.rev e)).2]
    simp [wind,circuit,mark,hit,f,h.ne q.a.edge,h.ne q.b.edge,au.symm,eq_comm]
    ring
  have c := trace_at h.toRegular p t u (hit · y) eq q.b.edge ub
  simp [hit,by'] at c
  have t₁ := t _ _ q.b.edge
  have t₂ := t _ _ q.c.edge
  rw [q.b.next] at t₁
  rw [q.c.next] at t₂
  linarith [out vo _ _ q.d.edge vb,out bo _ _ (h.rev ub) (h.rev vb)]

structure Allowed (A : Atlas) (x u y v : Label) : Prop where
  box : A.Box x u y v
  exact_two : ∀ a, A.edge x a → A.edge y a → a = u ∨ a = v

theorem Box.choose (q : A.Box x u y v) (h : A.Sphere) :
    A.Allowed x u y v ∨ A.Allowed u y v x := by
  by_cases ha : ∃ a, A.edge x a ∧ A.edge y a ∧ a ≠ u ∧ a ≠ v
  · obtain ⟨a,xa,ya,au,av⟩ := ha
    refine Or.inr ⟨q.rot,fun b ub vb => ?_⟩
    by_contra hb
    exact q.no_cross h xa ya au av ub vb (fun t => hb (Or.inr t)) (fun t => hb (Or.inl t))
  · refine Or.inl ⟨q,fun b xb yb => ?_⟩
    by_contra hb
    exact ha ⟨b,xb,yb,fun t => hb (Or.inl t),fun t => hb (Or.inr t)⟩

end T17.Drawing.Atlas

