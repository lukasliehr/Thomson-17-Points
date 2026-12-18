import T17.MapPotential

/-! A12.  One diagonal of each quadrilateral has exactly two common contacts. -/

noncomputable section
open T17.Counts Finset
namespace T17.Drawing
variable {E F : Type} {Y : Config} {M : Map E F} {x u y v a b : Label}

theorem side_jump (h : Contacts Y M) (hc : Corner M x u y)
    {p : F → ℝ} (ht : ∀ d, p (M.face d) - p (M.face (rev d)) = around M x u y a d)
    (hna : u ≠ a) {d e : Dart E} (hd : M.src d = u) (he : M.src e = u)
    (hd' : target M d = y) (he' : target M e ≠ y) :
    p (M.face d) - 1 = p (M.face e) :=
  have ux : u ≠ x := (mem_neighbors.mp (hc.adj h).1).1
  have uy : u ≠ y := (mem_neighbors.mp (h.reverse (hc.adj h).2)).1
  have del (i : Dart E) (hi : M.src i = u) :
      p (M.face i) - p (M.face (rev i)) =
      (if target M i = y then (1:ℝ) else 0) - (if target M (rotate M i) = y then 1 else 0) := by
    rw [ht]
    simp [around,directed,hi,ux,uy,hna,← hc.next_target h i hi]
    ring
  by simpa [hd',he'] using at_vertex M p u
        (fun i => if target M i = y then (1:ℝ) else 0) del d e hd he

variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

/-- A path x-a-y closes the two sides x-u-y to a cycle.  If another
    path u-b-v avoids that cycle in its interior, face potentials along
    this path force the two sides at u to have the same value. -/
theorem paths_meet (q : Quad M x u y v) (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hxa : Adj Y x a) (hya : Adj Y y a) (hau : a ≠ u) (hav : a ≠ v)
    (hub : Adj Y u b) (hvb : Adj Y v b) (hbx : b ≠ x) (hby : b ≠ y) : b = a := by
  by_contra hba
  obtain ⟨p,hp⟩ := potential h K (q.corner.adj h).1 (q.corner.adj h).2 hya (h.reverse hxa)
  have vo : Outside x u y a v :=
    ⟨(mem_neighbors.mp (h.reverse (q.turn.turn.corner.adj h).2)).1,
      q.turn.opposite_ne h hd,(mem_neighbors.mp (q.turn.corner.adj h).2).1,hav.symm⟩
  have bo : Outside x u y a b := ⟨hbx,(mem_neighbors.mp hub).1,hby,hba⟩
  obtain ⟨d,dx,du,dy,dv,_⟩ := q
  obtain ⟨e,eu,eb⟩ := (h.edges _ _).mp hub
  obtain ⟨f,fv,fb⟩ := (h.edges _ _).mp hvb
  have es : target M (M.step d) = y := (M.step_src _).symm.trans dy
  have en : target M e ≠ y := fun eq => hby (eb.symm.trans eq)
  have h₁ := side_jump h (show Corner M x u y from ⟨d,dx,du,dy⟩)
    hp hau.symm du eu es en
  have h₂ := outside_const hp vo dv fv
  have h₃ := outside_const hp bo eb fb
  have h₄ := outside_delta hp bo eb
  have h₅ := outside_delta hp vo fv
  simp only [M.step_face,rev_rev] at h₁ h₂ h₄
  linarith

theorem no_both (q : Quad M x u y v) (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (fac : Facial Y M)
    (hxa : Adj Y x a) (hya : Adj Y y a) (hau : a ≠ u) (hav : a ≠ v)
    (hub : Adj Y u b) (hvb : Adj Y v b) (hbx : b ≠ x) (hby : b ≠ y) : False :=
  have e := paths_meet q h hd K hxa hya hau hav hub hvb hbx hby
  q.no_wheel h hd fac hxa (e ▸ hub) hya

def admissibleDiagonal (Y : Config) (x y u v : Label) : Prop :=
  ¬Adj Y x y ∧ neighbors Y x ∩ neighbors Y y = {u,v}

theorem admissible_diagonal (q : Quad M x u y v) (h : Contacts Y M)
    (hd : Degrees Y) (K : Fan M) (fac : Facial Y M) :
    admissibleDiagonal Y x y u v ∨ admissibleDiagonal Y u v y x := by
  by_cases ha : ∃ a, Adj Y x a ∧ Adj Y y a ∧ a ≠ u ∧ a ≠ v
  · obtain ⟨a,hxa,hya,hau,hav⟩ := ha
    refine Or.inr ⟨q.no_diagonal h hd fac,?_⟩
    ext b
    rw [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨ub,vb⟩
      by_contra hb
      exact no_both q h hd K fac hxa hya hau hav ub vb
        (fun e => hb (Or.inr e)) (fun e => hb (Or.inl e))
    · rintro (rfl|rfl)
      · exact (q.common h).2
      · exact (q.common h).1
  · refine Or.inl ⟨q.turn.turn.turn.no_diagonal h hd fac,?_⟩
    ext a
    rw [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨xa,ya⟩
      by_contra hb
      exact ha ⟨a,xa,ya,fun e => hb (Or.inl e),fun e => hb (Or.inr e)⟩
    · rintro (rfl|rfl)
      · exact (q.turn.turn.turn.common h).2
      · exact (q.turn.turn.turn.common h).1

end T17.Drawing
#print axioms T17.Drawing.admissible_diagonal

