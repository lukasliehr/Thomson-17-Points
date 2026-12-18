import T17.MapDiagonals

/-! A12. A spherical map with a successor at each directed edge.
    The integer labels stay fixed as quadrilaterals are triangulated. -/

noncomputable section
open Finset T17.Counts
open scoped Classical

namespace T17.Drawing

structure Atlas where
  edge : Label → Label → Prop
  turn : Label → Label → Label

namespace Atlas
variable {A : Atlas} {x u y v z a b : Label}

def nbr (A : Atlas) (x : Label) := univ.filter (A.edge x)

@[simp] theorem mem_nbr : u ∈ A.nbr x ↔ A.edge x u := by simp [nbr]

structure Arc (A : Atlas) (x u y : Label) : Prop where
  edge : A.edge x u
  next : A.turn x u = y

structure Tri (A : Atlas) (x u y : Label) : Prop where
  a : A.Arc x u y
  b : A.Arc u y x
  c : A.Arc y x u

structure Box (A : Atlas) (x u y v : Label) : Prop where
  a : A.Arc x u y
  b : A.Arc u y v
  c : A.Arc y v x
  d : A.Arc v x u

theorem Tri.rot (t : A.Tri x u y) : A.Tri u y x := ⟨t.b,t.c,t.a⟩
theorem Box.rot (q : A.Box x u y v) : A.Box u y v x := ⟨q.b,q.c,q.d,q.a⟩

def LocalCycle (A : Atlas) : Prop :=
  ∀ u (P : Label → Prop), (∀ x, A.edge x u → P x → P (A.turn x u)) →
    ∀ x, A.edge x u → P x → ∀ y, A.edge y u → P y

def Short (A : Atlas) : Prop :=
  ∀ x u, A.edge x u → (∃ y, A.Tri x u y) ∨ (∃ y v, A.Box x u y v)

def Full (A : Atlas) : Prop :=
  ∀ x u y, A.edge x u → A.edge u y → A.edge y x → A.Tri x u y ∨ A.Tri y u x

structure Regular (A : Atlas) : Prop where
  rev : ∀ {i j}, A.edge i j → A.edge j i
  ne : ∀ {i j}, A.edge i j → i ≠ j
  degree : ∀ i, 4 ≤ (A.nbr i).card
  cycle : A.LocalCycle
  short : A.Short
  clique : A.Full

abbrev Route := List (Label × Label)

def hit (x u : Label) : ℝ := if x = u then 1 else 0

def flux (L : Route) (i : Label) :=
  (L.map fun e => hit e.1 i - hit e.2 i).sum

def mark (x u a b : Label) : ℝ :=
  hit x a * hit u b - hit x b * hit u a

def wind (L : Route) (a b : Label) :=
  (L.map fun e => mark e.1 e.2 a b).sum

def Fits (A : Atlas) (L : Route) : Prop := ∀ e ∈ L, A.edge e.1 e.2

def Fills (A : Atlas) : Prop :=
  ∀ L : Route, A.Fits L → (∀ i, flux L i = 0) →
    ∃ p : Label → Label → ℝ, ∀ a b, A.edge a b →
      p a b = p b (A.turn a b) ∧ p a b - p b a = wind L a b

structure Sphere (A : Atlas) : Prop extends A.Regular where
  fill : A.Fills

theorem Regular.pre (h : A.Regular) (e : A.edge u y) : ∃ x, A.Arc x u y := by
  rcases h.short _ _ e with ⟨x,t⟩|⟨v,x,q⟩
  · exact ⟨_,t.c⟩
  · exact ⟨_,q.d⟩

theorem Regular.post (h : A.Regular) (e : A.edge x u) : A.edge u (A.turn x u) := by
  rcases h.short _ _ e with ⟨y,t⟩ | ⟨y,v,q⟩
  · rw [t.a.next]; exact t.b.edge
  · rw [q.a.next]; exact q.b.edge

theorem Regular.inj (h : A.Regular) (e : A.edge x u) (f : A.edge y u)
    (he : A.turn x u = A.turn y u) : x = y := by
  let g : {i // A.edge i u} → {i // A.edge i u} := fun i => ⟨A.turn i u,h.rev (h.post i.2)⟩
  have surj : Function.Surjective g := by
    rintro ⟨j,hj⟩
    obtain ⟨i,hi⟩ := h.pre (h.rev hj)
    exact ⟨⟨i,hi.edge⟩,Subtype.ext hi.next⟩
  have hin := (Finite.injective_iff_surjective (f:=g)).mpr surj
  exact congrArg Subtype.val (hin (a₁ := ⟨x,e⟩) (a₂ := ⟨y,f⟩) (Subtype.ext he))

theorem Regular.no_small (h : A.Regular) (u : Label) (s : Finset Label)
    (hs : s.card ≤ 3) (hx : x ∈ s) (he : A.edge x u)
    (closed : ∀ i ∈ s, A.turn i u ∈ s) : False :=
  have sub : A.nbr u ⊆ s := fun j hj => h.cycle u (· ∈ s)
    (fun _ _ hi => closed _ hi) x he hx j (h.rev (mem_nbr.mp hj))
  have hle := (h.degree u).trans ((card_le_card sub).trans hs)
  by omega

theorem Regular.back (h : A.Regular) (e : A.edge x u) : A.turn x u ≠ x :=
  fun he => h.no_small u {x} (by simp) (by simp) e
    (fun i hi => by simp only [mem_singleton] at hi ⊢; rw [hi,he])

theorem Arc.not_rev (e : A.Arc x u y) (h : A.Regular) (r : A.Arc y u x) : False :=
  h.no_small u {x,y} ((card_insert_le _ _).trans (by simp)) (by simp) e.edge (by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl <;> simp [e.next,r.next])

theorem Box.not_tri (q : A.Box x u y v) (h : A.Regular) (t : A.Tri x u z) : False := by
  have eq := t.a.next.symm.trans q.a.next
  subst z
  exact (h.ne q.d.edge) (q.b.next.symm.trans t.b.next)

theorem Box.dist (q : A.Box x u y v) (h : A.Regular) :
    x ≠ u ∧ x ≠ y ∧ x ≠ v ∧ u ≠ y ∧ u ≠ v ∧ y ≠ v :=
  ⟨h.ne q.a.edge, fun e => h.back q.a.edge (q.a.next.trans e.symm), h.ne (h.rev q.d.edge),
    h.ne q.b.edge, fun e => h.back q.b.edge (q.b.next.trans e.symm), h.ne q.c.edge⟩

theorem Box.diag (q : A.Box x u y v) (h : A.Regular) : ¬A.edge x y := by
  intro e
  rcases h.clique _ _ _ q.a.edge q.b.edge (h.rev e) with t|t
  · exact q.not_tri h t
  · exact q.a.not_rev h t.a

end Atlas
end T17.Drawing

