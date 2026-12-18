import T17.LabelsRouting

/-! A19. A maximizing pair can be chosen at any tie. Closed upper bands,
the isolated equatorial test, direct trees and grouped trees are precisely
the four external exclusion statements consumed by the reduction. -/
namespace T17.Labels
noncomputable section

inductive Band
  | first | middle | last

def Band.lo : Band → ℝ
  | .first => 65 / 100
  | .middle => 675 / 1000
  | .last => 70 / 100

def Band.hi : Band → ℝ
  | .first => 675 / 1000
  | .middle => 70 / 100
  | .last => 734 / 1000

def pilotFloor (v : Bool) : ℝ := if v then 395 / 1000 else 38 / 100

def hasMark (Z : Config) (v : Bool) (s : Nat) (m : ℝ) : Prop :=
  realizes Z s ∧ value Z (representative v) = m ∧ below Z m

def second (Y : Config) (r : Row) (e : Event) : Prop :=
  e.vertical = false → value Y e.added ≤ 44 / 100 →
    ∃ f ∈ r.events, f.added ≠ e.added ∧ 35 / 100 < value Y f.added

def active (g : Group) (e : Event) : Prop :=
  ∃ p ∈ g.active, p.1 = e.vertical ∧ (patterns p.1)[p.2]? = some e.image

/-- Mathematical conclusions still required from C15, C16 and C17 at a
candidate minimizer. All marked cases are about actual permutations of Y. -/
structure LargeCases (Y : Config) : Prop where
  upper : ∀ (σ : Equiv.Perm Vertex) (v : Bool) (s : Nat) (m : ℝ) (b : Band),
    s ∈ patterns v → hasMark (Y ∘ σ) v s m → b.lo ≤ m → m ≤ b.hi → False
  isolated : ∀ (σ : Equiv.Perm Vertex) (s : Nat) (m : ℝ),
    s ∈ patterns false → hasMark (Y ∘ σ) false s m → 38 / 100 ≤ m → m ≤ 44 / 100 →
    (∀ i j, edge diagonals i j = true → joins (representative false) i j = false →
      ip (Y ∘ σ) i j ≤ 35 / 100) → False
  pilot : ∀ (σ : Equiv.Perm Vertex) (p : Job) (s : Nat) (m : ℝ),
    p ∈ direct → (patterns p.1)[p.2]? = some s → hasMark (Y ∘ σ) p.1 s m →
    pilotFloor p.1 ≤ m → m ≤ 65 / 100 → False
  grouped : ∀ (r : Row) (g : Group) (e : Event), r ∈ targets → g ∈ groups →
    g.graph = r.graph → e ∈ r.events → active g e → realizes Y r.additions →
    below Y (value Y e.added) → 40 / 100 < value Y e.added →
    value Y e.added < 65 / 100 → second Y r e → False

theorem upper_cover (m : ℝ) (h1 : 65 / 100 ≤ m) (h2 : m ≤ 734 / 1000) :
    ∃ b : Band, b.lo ≤ m ∧ m ≤ b.hi :=
  (le_total m (675 / 1000)).elim (fun h => ⟨.first,h1,h⟩) fun h =>
    (le_total m (70 / 100)).elim (fun k => ⟨.middle,h,k⟩) fun k => ⟨.last,k,h2⟩

theorem pilot_floor_le (v : Bool) : pilotFloor v ≤ 40 / 100 :=
  match v with
  | true => by norm_num [pilotFloor]
  | false => by norm_num [pilotFloor]

theorem event_marked {Y : Config} {r : Row} (hr : r ∈ targets) {e : Event}
    (he : e ∈ r.events) (hy : realizes Y r.additions) (hm : below Y (value Y e.added)) :
    hasMark (Y ∘ pull (marking hr he)) e.vertical e.image (value Y e.added) :=
  ⟨realizes_marked hr he hy,
    marked_value hr he (event_spec hr he).2.2.2.2.1,
    below_marked hr he hm⟩

theorem small_other {Y : Config} {r : Row} (hr : r ∈ targets) {e : Event}
    (he : e ∈ r.events) (hy : realizes Y r.additions)
    (hno : ¬ ∃ f ∈ r.events, f.added ≠ e.added ∧ 35 / 100 < value Y f.added)
    (i j : Vertex) (hd : edge diagonals i j = true)
    (hother : joins (representative e.vertical) i j = false) :
    ip (Y ∘ pull (marking hr he)) i j ≤ 35 / 100 :=
  let τ := marking hr he
  have hd' : edge diagonals (τ.symm i) (τ.symm j) = true :=
    (marked_diagonals hr he _ _).trans (by simpa only [τ, Equiv.apply_symm_apply] using hd)
  le_of_not_gt fun hg =>
    have h1 : 35 / 100 < ip Y (τ.symm i) (τ.symm j) :=
      hg.trans_eq (ip_pull _ _ _ _)
    have ha := added_of_large hy hd' ((by norm_num : (33:ℝ)/100 ≤ 35/100).trans h1.le)
    ((((row_spec hr).2.1 _ _).2 ha).2).elim fun f ⟨hf, hj⟩ =>
      have hne : f.added ≠ e.added := fun h =>
        have hj' : joins e.added (τ.symm i) (τ.symm j) = true := h ▸ hj
        have hp := transport_joins τ hj' (event_spec hr he).2.2.2.2.1
        Bool.false_ne_true (hother.symm.trans
          (by simpa only [Equiv.apply_symm_apply] using hp))
      hno ⟨f,hf,hne,h1.trans_eq (value_of_joins Y hj).symm⟩

theorem has_second {Y : Config} {r : Row} (hr : r ∈ targets) {e : Event}
    (he : e ∈ r.events) (hy : realizes Y r.additions) (hm : below Y (value Y e.added))
    (hlarge : 40 / 100 < value Y e.added) (hcases : LargeCases Y) : second Y r e :=
  fun hv h44 => Classical.byContradiction fun hno =>
    hcases.isolated (pull (marking hr he)) e.image (value Y e.added)
      (hv ▸ (event_spec hr he).2.1) (hv ▸ event_marked hr he hy hm)
      ((by norm_num : (38:ℝ)/100 ≤ 40/100).trans hlarge.le) h44 (hv ▸ small_other hr he hy hno)

theorem large_impossible {Y : Config} {r : Row} (hr : r ∈ targets) {e : Event}
    (he : e ∈ r.events) (hy : realizes Y r.additions) (hm : below Y (value Y e.added))
    (hlarge : 40 / 100 < value Y e.added) (hcap : value Y e.added ≤ 734 / 1000)
    (hcases : LargeCases Y) : False :=
  let σ := pull (marking hr he)
  have hmark := event_marked hr he hy hm
  have h65 : value Y e.added < 65 / 100 := lt_of_not_ge fun h =>
    (upper_cover _ h hcap).elim fun b ⟨h1,h2⟩ =>
      hcases.upper σ _ _ _ b (event_spec hr he).2.1 hmark h1 h2
  (event_route hr he).elim
    (fun ⟨p,hp,hv,hi⟩ =>
      hcases.pilot σ p _ _ hp hi (hv.symm ▸ hmark)
        ((pilot_floor_le _).trans hlarge.le) h65.le)
    (fun ⟨g,hg,hgr,hactive⟩ =>
      hcases.grouped r g e hr hg hgr he hactive hy hm hlarge h65
        (has_second hr he hy hm hlarge hcases))

theorem A19 {Y : Config} {r : Row} (hr : r ∈ targets) (hy : realizes Y r.additions)
    (hcap : below Y (734 / 1000)) (hcases : LargeCases Y) : below Y (40 / 100) :=
  (max_exists Y).elim fun e ⟨he,hm⟩ =>
    have hle : value Y e ≤ 40 / 100 := le_of_not_gt fun hlarge =>
      have hd := diagonal_of_mem he
      have ha := added_of_large hy hd ((by norm_num : (33:ℝ)/100 ≤ 40/100).trans hlarge.le)
      ((((row_spec hr).2.1 _ _).2 ha).2).elim fun f ⟨hf,hj⟩ =>
        have hEq : value Y f.added = value Y e := value_of_joins Y hj
        large_impossible hr hf hy (hEq.symm ▸ hm) (hEq.symm ▸ hlarge)
          (hEq.le.trans (hcap _ _ hd)) hcases
    fun i j hd => (hm i j hd).trans hle

end
end T17.Labels

