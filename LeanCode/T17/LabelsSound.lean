import T17.LabelsChecks

/-! Semantics of the finite checks for the original and marked graphs. -/
namespace T17.Labels
open CAP.Enum
noncomputable section

theorem base_iff (i j : Vertex) :
    edge base i j = true ↔ ∃ e ∈ basePairs, joins e i j = true :=
  (eq_of_beq (Bool.and_eq_true_iff.mp (allPairs_sound shape_checked i j)).1).symm ▸
    List.any_eq_true

theorem diagonal_iff (i j : Vertex) :
    edge diagonals i j = true ↔ ∃ e ∈ qDiagonals, joins e i j = true :=
  (eq_of_beq (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (allPairs_sound shape_checked i j)).2).1).symm ▸
    List.any_eq_true

theorem disjoint (i j : Vertex) (hd : edge diagonals i j = true) :
    edge base i j = false :=
  Bool.eq_false_iff.mpr (fun hb =>
    let h := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (allPairs_sound shape_checked i j)).2).2
    Bool.false_ne_true (by simpa only [hb, hd, Bool.and_self, Bool.not_true] using h))

theorem joins_iff (e : Pair) (i j : Vertex) :
    joins e i j = true ↔ (e.1 = i ∧ e.2 = j) ∨ (e.1 = j ∧ e.2 = i) := by
  simp [joins]

theorem no_loop (g : Nat) (i : Vertex) : edge g i i = false := by
  simp [edge]

theorem row_spec {r : Row} (hr : r ∈ targets) :
    r.labels.valid = true ∧
    (∀ i j, edge r.graph (r.labels.fn i) (r.labels.fn j) = augmented r.additions i j ∧
      (edge r.additions i j = true →
        edge diagonals i j = true ∧ ∃ e ∈ r.events, joins e.added i j = true)) ∧
    (∀ q ∈ quadrilaterals,
      ¬ (edge r.additions q.1.1 q.1.2 = true ∧ edge r.additions q.2.1 q.2.2 = true)) ∧
    (∀ e ∈ r.events, eventOK r e = true) :=
  let h := (allList_iff _ _).mp rows_checked r hr
  let h1 := Bool.and_eq_true_iff.mp h
  let h2 := Bool.and_eq_true_iff.mp h1.2
  let h3 := Bool.and_eq_true_iff.mp h2.2
  ⟨h1.1,
    fun i j =>
      let u := Bool.and_eq_true_iff.mp (allPairs_sound h2.1 i j)
      ⟨eq_of_beq u.1, fun hAdd => by
        simpa only [hAdd, if_true, Bool.and_eq_true_iff, List.any_eq_true] using u.2⟩,
    fun q hq hBoth =>
      let u := (allList_iff _ _).mp h3.1 q hq
      Bool.false_ne_true (by
        simpa only [hBoth.1, hBoth.2, Bool.and_self, Bool.not_true] using u),
    (allList_iff _ _).mp h3.2⟩

def labelling {r : Row} (hr : r ∈ targets) := r.labels.perm (row_spec hr).1

theorem labelled_edges {r : Row} (hr : r ∈ targets) (i j : Vertex) :
    edge r.graph (labelling hr i) (labelling hr j) = augmented r.additions i j :=
  ((row_spec hr).2.1 i j).1

theorem added_diagonal {r : Row} (hr : r ∈ targets) {i j : Vertex}
    (ha : edge r.additions i j = true) : edge diagonals i j = true :=
  (((row_spec hr).2.1 i j).2 ha).1

theorem one_per_face {r : Row} (hr : r ∈ targets) (q : Pair × Pair)
    (hq : q ∈ quadrilaterals) :
    ¬ (edge r.additions q.1.1 q.1.2 = true ∧ edge r.additions q.2.1 q.2.2 = true) :=
  (row_spec hr).2.2.1 q hq

theorem move_spec {p : Code} (hp : p ∈ moves) :
    p.valid = true ∧
    (∀ i j, edge base i j = edge base (p.fn i) (p.fn j) ∧
           edge diagonals i j = edge diagonals (p.fn i) (p.fn j)) :=
  let h := Bool.and_eq_true_iff.mp ((allList_iff _ _).mp moves_checked p hp)
  ⟨h.1, fun i j =>
    let u := Bool.and_eq_true_iff.mp (allPairs_sound h.2 i j)
    ⟨eq_of_beq u.1, eq_of_beq u.2⟩⟩

theorem event_spec {r : Row} (hr : r ∈ targets) {e : Event} (he : e ∈ r.events) :
    e.move ∈ moves ∧
    e.image ∈ patterns e.vertical ∧
    edge r.additions e.added.1 e.added.2 = true ∧
    joins e.original (labelling hr e.added.1) (labelling hr e.added.2) = true ∧
    joins (representative e.vertical) (e.move.fn e.added.1) (e.move.fn e.added.2) = true ∧
    (∀ i, digit e.toMarked (labelling hr i) = (e.move.fn i).val) ∧
    (∀ i j, edge r.additions i j = edge e.image (e.move.fn i) (e.move.fn j)) :=
  let h1 := Bool.and_eq_true_iff.mp ((row_spec hr).2.2.2 e he)
  let h2 := Bool.and_eq_true_iff.mp h1.2
  let h3 := Bool.and_eq_true_iff.mp h2.2
  let h4 := Bool.and_eq_true_iff.mp h3.2
  let h5 := Bool.and_eq_true_iff.mp h4.2
  let h6 := Bool.and_eq_true_iff.mp h5.2
  ⟨List.contains_iff_mem.mp h1.1, List.contains_iff_mem.mp h2.1,
    h3.1, h4.1, h5.1, fun i => eq_of_beq (allV_sound h6.1 i),
    fun i j => eq_of_beq (allPairs_sound h6.2 i j)⟩

def marking {r : Row} (hr : r ∈ targets) {e : Event} (he : e ∈ r.events) :=
  e.move.perm (move_spec (event_spec hr he).1).1

theorem marked_edges {r : Row} (hr : r ∈ targets) {e : Event} (he : e ∈ r.events)
    (i j : Vertex) :
    augmented r.additions i j = augmented e.image (marking hr he i) (marking hr he j) :=
  congrArg₂ Bool.or ((move_spec (event_spec hr he).1).2 i j).1
      ((event_spec hr he).2.2.2.2.2.2 i j)

theorem marked_diagonals {r : Row} (hr : r ∈ targets) {e : Event} (he : e ∈ r.events)
    (i j : Vertex) :
    edge diagonals i j = edge diagonals (marking hr he i) (marking hr he j) :=
  ((move_spec (event_spec hr he).1).2 i j).2

def originalToMarked {r : Row} (hr : r ∈ targets) {e : Event} (he : e ∈ r.events) :=
  (labelling hr).symm.trans (marking hr he)

theorem original_to_marked {r : Row} (hr : r ∈ targets) {e : Event} (he : e ∈ r.events)
    (i : Vertex) :
    digit e.toMarked i = (originalToMarked hr he i).val := by
  simpa only [Equiv.apply_symm_apply] using!
    (event_spec hr he).2.2.2.2.2.1 ((labelling hr).symm i)

theorem original_marked_edges {r : Row} (hr : r ∈ targets) {e : Event} (he : e ∈ r.events)
    (i j : Vertex) :
    edge r.graph i j = augmented e.image (originalToMarked hr he i) (originalToMarked hr he j) := by
  simpa only [Equiv.apply_symm_apply] using!
    (labelled_edges hr ((labelling hr).symm i) ((labelling hr).symm j)).trans
      (marked_edges hr he _ _)

theorem joins_swap {d : Pair} {i j : Vertex} (h : joins d i j = true) :
    joins d j i = true :=
  (joins_iff _ _ _).mpr ((joins_iff _ _ _).mp h).symm

theorem transport_joins {e d : Pair} {i j : Vertex} (f : Vertex → Vertex)
    (h : joins e i j = true) (h' : joins d (f e.1) (f e.2) = true) :
    joins d (f i) (f j) = true :=
  ((joins_iff _ _ _).mp h).elim
    (fun ⟨h1,h2⟩ => h1 ▸ h2 ▸ h')
    (fun ⟨h1,h2⟩ => h1 ▸ h2 ▸ joins_swap h')

/-- Every added edge has a marking witness. The same witness covers either
order of its endpoints and transfers all the original contact bits. -/
theorem mark_any {r : Row} (hr : r ∈ targets) {i j : Vertex}
    (ha : edge r.additions i j = true) :
    ∃ e, ∃ he : e ∈ r.events, e.image ∈ patterns e.vertical ∧
      joins e.original (labelling hr i) (labelling hr j) = true ∧
      joins (representative e.vertical) (marking hr he i) (marking hr he j) = true :=
  ((((row_spec hr).2.1 i j).2 ha).2).elim fun e ⟨he, hj⟩ =>
    let u := event_spec hr he
    ⟨e, he, u.2.1, transport_joins _ hj u.2.2.2.1, transport_joins _ hj u.2.2.2.2.1⟩

end
end T17.Labels

