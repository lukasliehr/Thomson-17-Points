import T17.Basic
import T17.LabelsGram
import Mathlib.Data.Finset.Max

/-! C11 and A16. Graph masks and ordered pairs are always in the paper's
label order. Configurations are always in Showcase order. The permutation
`order` converts the latter labels to the former. -/
namespace T17.Labels
open scoped RealInnerProductSpace
noncomputable section

private def ringCode : Code := ⟨10996295899994555885763748, 7332922407306686666094729⟩

def order : Equiv.Perm Vertex := ringCode.perm (by decide +kernel)

theorem order_labels :
    (List.finRange 17).map order = [4,5,15,14,1,8,16,13,12,0,11,10,6,7,2,3,9] := by
  decide +kernel

def ip (Y : Config) (i j : Vertex) : ℝ := ⟪Y (order.symm i), Y (order.symm j)⟫

def value (Y : Config) (e : Pair) := ip Y e.1 e.2

def realizes (Y : Config) (s : Nat) : Prop :=
  ∀ i j, i ≠ j → (33 / 100 ≤ ip Y i j ↔ augmented s i j = true)

def below (Y : Config) (u : ℝ) : Prop :=
  ∀ i j, edge diagonals i j = true → ip Y i j ≤ u

/-- Input delivered by the preceding graph exclusions. The permutation
takes the graph6 vertex labels to the labels of the competitor. -/
def forwarded (Y : Config) : Prop :=
  ∃ r ∈ targets, ∃ σ : Equiv.Perm Vertex,
    ∀ i j, i ≠ j → ((33:ℝ)/100 ≤ ⟪Y (σ i), Y (σ j)⟫ ↔ edge r.graph i j = true)

theorem A16 {Y : Config} (h : forwarded Y) :
    ∃ r ∈ targets, ∃ σ : Equiv.Perm Vertex, realizes (Y ∘ σ) r.additions :=
  h.elim fun r ⟨hr, σ, hσ⟩ =>
    ⟨r, hr, order.trans ((labelling hr).trans σ), fun i j hij => by
      simpa only [ip, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
        labelled_edges hr] using
        hσ (labelling hr i) (labelling hr j) ((labelling hr).injective.ne hij)⟩

theorem added_of_large {Y : Config} {s : Nat} (hy : realizes Y s)
    {i j : Vertex} (hd : edge diagonals i j = true) (h : 33 / 100 ≤ ip Y i j) :
    edge s i j = true :=
  have hne : i ≠ j := fun he => Bool.false_ne_true ((no_loop diagonals j).symm.trans (he ▸ hd))
  have ha := (hy i j hne).mp h
  by simpa only [augmented, disjoint i j hd, Bool.false_or] using ha

theorem value_of_joins (Y : Config) {e : Pair} {i j : Vertex} (h : joins e i j = true) :
    value Y e = ip Y i j :=
  ((joins_iff _ _ _).mp h).elim
    (fun ⟨h1,h2⟩ => congrArg₂ (ip Y) h1 h2)
    (fun ⟨h1,h2⟩ => (congrArg₂ (ip Y) h1 h2).trans (real_inner_comm _ _))

theorem max_exists (Y : Config) :
    ∃ e ∈ qDiagonals, below Y (value Y e) :=
  have hn : qDiagonals.toFinset.Nonempty :=
    ⟨(0,1), List.mem_toFinset.mpr (by decide +kernel)⟩
  (Finset.exists_max_image _ (value Y) hn).elim fun e ⟨he, hm⟩ =>
    ⟨e, List.mem_toFinset.mp he, fun i j hd =>
      ((diagonal_iff i j).mp hd).elim fun f ⟨hf, hj⟩ =>
        (value_of_joins Y hj).symm.le.trans (hm f (List.mem_toFinset.mpr hf))⟩

theorem diagonal_of_mem {e : Pair} (he : e ∈ qDiagonals) :
    edge diagonals e.1 e.2 = true :=
  (diagonal_iff _ _).mpr ⟨e, he, (joins_iff _ _ _).mpr (.inl ⟨rfl,rfl⟩)⟩

/-- Pull a permutation of the ring labels back to the indices of a configuration. -/
def pull (τ : Equiv.Perm Vertex) : Equiv.Perm Vertex :=
  order.trans (τ.symm.trans order.symm)

theorem ip_pull (Y : Config) (τ : Equiv.Perm Vertex) (i j : Vertex) :
    ip (Y ∘ pull τ) i j = ip Y (τ.symm i) (τ.symm j) := by
  simp only [ip, pull, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem realizes_marked {Y : Config} {r : Row} (hr : r ∈ targets)
    {e : Event} (he : e ∈ r.events) (hy : realizes Y r.additions) :
    realizes (Y ∘ pull (marking hr he)) e.image :=
  fun i j hij =>
    let τ := marking hr he
    have hx := hy (τ.symm i) (τ.symm j) (τ.symm.injective.ne hij)
    by simpa only [ip_pull, τ, marked_edges hr he, Equiv.apply_symm_apply] using hx

theorem below_marked {Y : Config} {r : Row} (hr : r ∈ targets)
    {e : Event} (he : e ∈ r.events) {u : ℝ} (hy : below Y u) :
    below (Y ∘ pull (marking hr he)) u :=
  fun i j hd =>
    let τ := marking hr he
    have h : edge diagonals (τ.symm i) (τ.symm j) = true :=
      (marked_diagonals hr he _ _).trans (by simpa only [τ, Equiv.apply_symm_apply] using hd)
    (ip_pull _ _ _ _).le.trans (hy _ _ h)

theorem marked_value {Y : Config} {r : Row} (hr : r ∈ targets)
    {e : Event} (he : e ∈ r.events) {i j : Vertex}
    (hj : joins (representative e.vertical) (marking hr he i) (marking hr he j) = true) :
    value (Y ∘ pull (marking hr he)) (representative e.vertical) = ip Y i j :=
  (value_of_joins _ hj).trans (by simp only [ip_pull, Equiv.symm_apply_apply])

/-- A maximum at any of the ten diagonal positions, with ties allowed, is
transported to the marked pair in one of the supplied 79 patterns. -/
theorem normalize_max {Y : Config} {r : Row} (hr : r ∈ targets)
    (hy : realizes Y r.additions) {i j : Vertex} (hd : edge diagonals i j = true)
    (hlarge : 33 / 100 ≤ ip Y i j) (hm : below Y (ip Y i j)) :
    ∃ v, ∃ s ∈ patterns v, ∃ σ : Equiv.Perm Vertex,
      realizes (Y ∘ σ) s ∧ value (Y ∘ σ) (representative v) = ip Y i j ∧
      below (Y ∘ σ) (ip Y i j) :=
  (mark_any hr (added_of_large hy hd hlarge)).elim fun e ⟨he, hp, _, hj⟩ =>
    ⟨e.vertical, e.image, hp, pull (marking hr he), realizes_marked hr he hy,
      marked_value hr he hj, below_marked hr he hm⟩

end
end T17.Labels

