import T17.GroupRunLoose
import T17.AngleLink

/-! A valid move permutes the products of a labelled group without changing
any of its hypotheses. The tests explicitly retain the marked pair and every
possible second diagonal, including when the maximum is tied. -/

noncomputable section
namespace T17.Speed.Orbit

open T17.Labels
open scoped RealInnerProductSpace

def applyEvent (p : Code) (e f : Event) : Bool :=
  joins e.added (p.fn f.added.1) (p.fn f.added.2)

/-- Event e before relabelling is represented by event f after relabelling. -/
def eventOK (p : Code) (r : Row) (e f : Event) : Bool :=
  applyEvent p e f && (e.image == f.image) && (e.vertical == f.vertical) &&
    r.events.all fun j => (j.added == e.added) || r.events.any fun k =>
      applyEvent p j k && (k.added != f.added)

def valid (r : Row) (p : Code) : Bool :=
  p.valid &&
  (allPairs fun i j =>
    (augmented r.additions i j == augmented r.additions (p.fn i) (p.fn j)) &&
    (edge diagonals i j == edge diagonals (p.fn i) (p.fn j)) &&
    ((Links.common r.additions i j).length == (Links.common r.additions (p.fn i) (p.fn j)).length)) &&
  r.events.all fun e => r.events.any (eventOK p r e)

variable {r : Row} {p : Code} {g : Group} {Y : Config} {e f : Event}

theorem valid.parts (h : valid r p = true) :
    p.valid = true ∧
    (∀ i j, augmented r.additions i j = augmented r.additions (p.fn i) (p.fn j) ∧
      edge diagonals i j = edge diagonals (p.fn i) (p.fn j) ∧
      (Links.common r.additions i j).length = (Links.common r.additions (p.fn i) (p.fn j)).length) ∧
    (∀ e ∈ r.events, ∃ f ∈ r.events, eventOK p r e f = true) := by
  have hh := Bool.and_eq_true_iff.mp h
  exact ⟨(Bool.and_eq_true_iff.mp hh.1).1,
    fun i j => by simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using
      allPairs_sound (Bool.and_eq_true_iff.mp hh.1).2 i j,
    fun e he => List.any_eq_true.mp (List.all_eq_true.mp hh.2 e he)⟩

def perm (h : valid r p = true) := pull (p.perm (valid.parts h).1).symm

theorem ip_perm (h : valid r p = true) (i j : Vertex) :
    ip (Y ∘ perm h) i j = ip Y (p.fn i) (p.fn j) :=
  ip_pull Y _ i j

theorem event_perm (h : valid r p = true) (hf : applyEvent p e f = true) :
    value (Y ∘ perm h) f.added = value Y e.added :=
  (ip_perm h f.added.1 f.added.2).trans (value_of_joins Y hf).symm

theorem transfer (h : valid r p = true) (hs : Survives Y r g e) :
    ∃ f, Survives (Y ∘ perm h) r g f ∧ value (Y ∘ perm h) f.added = value Y e.added := by
  obtain ⟨a,d,w⟩ := valid.parts h
  obtain ⟨f,hf,h₀⟩ := w e hs.member
  simp only [eventOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    bne_iff_ne] at h₀
  have hv := event_perm (Y:=Y) h h₀.1.1.1
  refine ⟨f, ⟨hf, ?_, fun i j hq => (ip_perm h i j).trans_le
    ((hs.maximum _ _ ((d i j).2.1.symm.trans hq)).trans_eq hv.symm),
    hs.large.trans_eq hv.symm, ?_⟩, hv⟩
  · simpa only [active, h₀.1.1.2, h₀.1.2] using hs.marked
  · intro hf₁ hf₂
    obtain ⟨q,hq,hne,hv'⟩ := hs.other (h₀.1.2.trans hf₁) (hv.symm.trans_le hf₂)
    obtain ⟨k,hk,hpk,hkj⟩ := (h₀.2 q hq).resolve_left hne
    exact ⟨k,hk,hkj,hv'.trans_eq (event_perm h hpk).symm⟩

theorem upper (h : valid r p = true) (hu : Pilot.Upper Y r.additions) :
    Pilot.Upper (Y ∘ perm h) r.additions := by
  have he := (valid.parts h).2.1
  have hn : ∀ i j, i ≠ j → p.fn i ≠ p.fn j :=
    fun _ _ hne => (p.perm (valid.parts h).1).injective.ne hne
  exact ⟨fun i j heq h0 h1 => (ip_perm h _ _).trans_le
      (hu.zero _ _ (hn i j heq) ((he i j).1.symm.trans h0) ((he i j).2.2.symm.trans h1)),
    fun i j heq h0 h1 => (ip_perm h _ _).trans_le
      (hu.one _ _ (hn i j heq) ((he i j).1.symm.trans h0) ((he i j).2.2.symm.trans h1)),
    fun i j heq h0 h1 => (ip_perm h _ _).trans_le
      (hu.many _ _ (hn i j heq) ((he i j).1.symm.trans h0) (h1.trans_eq (he i j).2.2))⟩

/-- The assumptions needed to inherit all contraction and pricing inequalities.
The first two premises are the actual sphere and Coulomb conditions. -/
structure Feasible (r : Row) (g : Group) (Y : Config) : Prop where
  adm : admissible Y
  bound : energy Y ≤ U
  cap : capped Y
  common : Pilot.Upper Y r.additions
  real : realizes Y r.additions
  max : ∃ e, Survives Y r g e ∧ value Y e.added < 65/100

theorem Feasible.move (hF : Feasible r g Y) (h : valid r p = true) :
    Feasible r g (Y ∘ perm h) := by
  have he : congruent (Y ∘ perm h) Y := ⟨LinearIsometryEquiv.refl ℝ V, perm h, fun _ => rfl⟩
  have hp := valid.parts h
  have hn : ∀ i j, i ≠ j → p.fn i ≠ p.fn j :=
    fun _ _ hne => (p.perm hp.1).injective.ne hne
  obtain ⟨e,he₁,he₂⟩ := hF.max
  obtain ⟨f,hf,hf'⟩ := transfer h he₁
  exact ⟨admissible_congruent he hF.adm, (energy_congruent he).trans_le hF.bound,
    fun i j hne => (ip_perm h _ _).trans_le (hF.cap _ _ (hn i j hne)), upper h hF.common,
    fun i j hne => by
      rw [ip_perm, (hp.2.1 i j).1]
      exact hF.real _ _ (hn i j hne), ⟨f,hf,hf'.trans_lt he₂⟩⟩

end T17.Speed.Orbit

