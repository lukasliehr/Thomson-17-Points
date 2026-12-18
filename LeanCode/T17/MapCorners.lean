import T17.MapConnectivity

/-! A10–A12. Local consequences of rotation and simple facial walks. -/

noncomputable section
open T17.Counts Finset
namespace T17.Drawing
variable {E F : Type} {Y : Config} {M : Map E F}

def target (M : Map E F) (d : Dart E) := M.src (rev d)
def rotate (M : Map E F) (d : Dart E) := M.step (rev d)
@[simp] theorem rotate_src (M : Map E F) (d : Dart E) : M.src (rotate M d) = M.src d := by
  simp [rotate, M.step_src]

def Corner (M : Map E F) (x u y : Label) : Prop :=
  ∃ d, M.src d = x ∧ M.src (M.step d) = u ∧ M.src (M.step (M.step d)) = y

def Triangle (M : Map E F) (x u y : Label) : Prop :=
  ∃ d, M.src d = x ∧ M.src (M.step d) = u ∧ M.src (M.step (M.step d)) = y ∧
    M.step (M.step (M.step d)) = d

def Quad (M : Map E F) (x u y v : Label) : Prop :=
  ∃ d, M.src d = x ∧ M.src (M.step d) = u ∧ M.src (M.step (M.step d)) = y ∧
    M.src (M.step (M.step (M.step d))) = v ∧ M.step (M.step (M.step (M.step d))) = d

def Facial (Y : Config) (M : Map E F) : Prop :=
  ∀ x u y, Adj Y x u → Adj Y u y → Adj Y y x →
    Triangle M x u y ∨ Triangle M y u x

variable {x u y v : Label}

theorem corner_iff : Corner M x u y ↔
    ∃ d, M.src d = u ∧ target M d = x ∧ target M (rotate M d) = y := by
  constructor
  · rintro ⟨d,rfl,rfl,rfl⟩
    exact ⟨rev d, (M.step_src d).symm, by simp [target], by simp [target,rotate,M.step_src]⟩
  · rintro ⟨d,rfl,rfl,rfl⟩
    exact ⟨rev d,rfl,by simp [M.step_src], M.step_src _⟩

theorem Triangle.corner (ht : Triangle M x u y) : Corner M x u y :=
  let ⟨d,a,b,c,_⟩ := ht; ⟨d,a,b,c⟩

theorem Quad.corner (hq : Quad M x u y v) : Corner M x u y :=
  let ⟨d,a,b,c,_,_⟩ := hq; ⟨d,a,b,c⟩

theorem Quad.turn (hq : Quad M x u y v) : Quad M u y v x :=
  let ⟨d,a,b,c,e,f⟩ := hq
  ⟨M.step d,b,c,e,by rw [f,a],congrArg M.step f⟩

theorem Corner.adj (hc : Corner M x u y) (h : Contacts Y M) : Adj Y x u ∧ Adj Y u y :=
  let ⟨d,a,b,c⟩ := hc
  ⟨(h.edges _ _).mpr ⟨d,a,(M.step_src _).symm.trans b⟩,
   (h.edges _ _).mpr ⟨M.step d,b,(M.step_src _).symm.trans c⟩⟩

variable [Fintype E]

theorem Corner.not_rev (hc : Corner M x u y) (h : Contacts Y M) (hd : Degrees Y) :
    ¬ Corner M y u x := by
  intro hr
  obtain ⟨d,ad,bd,cd⟩ := corner_iff.mp hc
  obtain ⟨e,ae,be,ce⟩ := corner_iff.mp hr
  have de : rotate M d = e := h.simple _ _ (by rw [rotate_src,ad,ae]) (cd.trans be.symm)
  have ed : rotate M e = d := h.simple _ _ (by rw [rotate_src,ae,ad]) (ce.trans bd.symm)
  classical
  have sub : outgoing M u ⊆ {d,e} := by
    intro f hf
    obtain ⟨n,hn⟩ := M.src_cycle d f (ad.trans (mem_filter.mp hf).2.symm)
    have loop (n : ℕ) : (rotate M)^[n] d ∈ ({d,e} : Finset (Dart E)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        rcases mem_insert.mp ih with eq|eq
        · simp [eq,de]
        · simp [mem_singleton.mp eq,ed]
    rw [← hn]
    exact loop n
  have hh := (card_le_card sub).trans (card_insert_le _ _)
  rw [h.degree_eq,card_singleton] at hh
  have := hd.lower u
  omega

theorem Quad.no_diagonal (hq : Quad M x u y v) (h : Contacts Y M)
    (hd : Degrees Y) (fac : Facial Y M) : ¬ Adj Y u v := by
  intro ha
  have c := hq.turn.turn.turn.corner
  rcases fac v x u (c.adj h).1 (c.adj h).2 ha with ht | ht
  · obtain ⟨d,a,b,_,_,eq⟩ := hq.turn.turn.turn
    obtain ⟨e,a',b',_,eq'⟩ := ht
    have de := h.simple d e (a.trans a'.symm)
      (by rw [← M.step_src, ← M.step_src e, b, b'])
    subst e
    rw [eq'] at eq
    exact h.no_loop d (congrArg M.src eq)
  · exact c.not_rev h hd ht.corner

variable [Fintype F] [DecidableEq E] [DecidableEq F]

theorem close_short (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (d : Dart E) :
    M.step (M.step (M.step d)) = d ∨ M.step (M.step (M.step (M.step d))) = d := by
  by_cases hp : M.step (M.step (M.step d)) = d
  · exact Or.inl hp
  right
  have hs := small_faces h hd K hr (M.face d)
  have h₁ : M.step d ≠ d := fun e => h.no_loop _ (congrArg M.src e)
  have h₂ : M.step (M.step d) ≠ d := fun e => h.no_return hd _ (congrArg M.src e)
  let s : Finset (Dart E) := {M.step (M.step (M.step d)), M.step (M.step d), M.step d,d}
  have ne (a b : Dart E) : M.step a = M.step b ↔ a = b := M.step.injective.eq_iff
  have e : s.card = 4 := by simp [s,ne,hp,h₁,h₂]
  have he : s = boundary M (M.face d) := by
    refine eq_of_subset_of_card_le ?_ (by omega)
    intro i hi
    simp only [s,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> simp [M.step_face]
  have ht : M.step (M.step (M.step (M.step d))) ∈ s := by rw [he]; simp [M.step_face]
  simpa [s,ne,hp,h₁,h₂] using ht

end T17.Drawing

