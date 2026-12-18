import Mathlib.Data.Real.Basic

/-!
A15. A checker over decoded instructions for closed chord boxes.
Coordinates are the 136 unordered pairs in certificate order. Each has its
own grid of 33 endpoints. The first box in a list is the next box to pop.
A low energy competitor must survive both contractions and cannot occur in
a box on which the leaf test succeeds. These obligations are explicit below.
-/
namespace T17.Trees

abbrev Pair := Fin 136
abbrev Cut := Fin 33
abbrev Box := Pair → Cut × Cut
abbrev Stack := List Box
abbrev Grid := Pair → Cut → ℝ
abbrev Chords := Pair → ℝ

def full : Box := fun _ => (0, 32)

def Contains (g : Grid) (x : Chords) (b : Box) : Prop :=
  ∀ i, g i (b i).1 ≤ x i ∧ x i ≤ g i (b i).2

def below (b : Box) (i : Pair) (k : Cut) : Box :=
  fun j => if j = i then ((b i).1, k) else b j

def above (b : Box) (i : Pair) (k : Cut) : Box :=
  fun j => if j = i then (k, (b i).2) else b j

variable {g : Grid} {x : Chords} {b : Box} {i : Pair} {k : Cut}

theorem below_contains (h : Contains g x b) (hk : x i ≤ g i k) :
    Contains g x (below b i k) :=
  fun j => if hj : j = i then by simpa [below, hj] using And.intro (h i).1 hk
    else by simpa [below, hj] using h j

theorem above_contains (h : Contains g x b) (hk : g i k ≤ x i) :
    Contains g x (above b i k) :=
  fun j => if hj : j = i then by simpa [above, hj] using And.intro hk (h i).2
    else by simpa [above, hj] using h j

theorem closed_split (h : Contains g x b) (i : Pair) (k : Cut) :
    Contains g x (below b i k) ∨ Contains g x (above b i k) :=
  (le_total (x i) (g i k)).imp (below_contains h) (above_contains h)

/-- The type of the payload is independent of the traversal.
The three non-split tags are 255, 253 and 252 respectively. -/
inductive Op (P : Type) where
  | price (w : P)
  | noMaximum
  | noAngle
  | split (i : Pair) (k : Cut) (highFirst : Bool)

structure Checker (P : Type) where
  trim : Box → Option Box
  angles : Box → Option Box
  price : Box → P → Bool

variable {P : Type} {c : Checker P}

def ordinary (price : Box → P → Bool) : Checker P := ⟨some, some, price⟩

/-- These obligations are pointwise. They only need to hold for candidates
that obey the graph domain, stationarity and energy ceiling conditions. -/
structure Sound (c : Checker P) (g : Grid) (x : Chords) : Prop where
  trim : ∀ b, Contains g x b → ∃ a, c.trim b = some a ∧ Contains g x a
  angles : ∀ b, Contains g x b → ∃ a, c.angles b = some a ∧ Contains g x a
  price : ∀ b w, c.price b w = true → ¬ Contains g x b

theorem ordinary_sound {price : Box → P → Bool}
    (h : ∀ b w, price b w = true → ¬ Contains g x b) : Sound (ordinary price) g x :=
  ⟨fun b hb => ⟨b, rfl, hb⟩, fun b hb => ⟨b, rfl, hb⟩, h⟩

def children (b : Box) (i : Pair) (k : Cut) (highFirst : Bool) : Stack :=
  if highFirst then [above b i k, below b i k] else [below b i k, above b i k]

def stepCore (c : Checker P) (b : Box) : Op P → Option Stack
  | .price w => if c.price b w then some [] else none
  | .split i k highFirst =>
    if (b i).1 < k ∧ k < (b i).2 then some (children b i k highFirst) else none
  | _ => none

def angular (c : Checker P) (enabled : Bool) (b : Box) : Option Box :=
  if enabled then c.angles b else some b

def step (c : Checker P) (enabled : Bool) (b : Box) (op : Op P) : Option Stack :=
  match c.trim b with
  | none => match op with
    | .noMaximum => some []
    | _ => none
  | some a => match angular c enabled a with
    | none => match op with
      | .noAngle => some []
      | _ => none
    | some t => stepCore c t op

/-- Reject trailing instructions and return the exact pending stack on success. -/
def run (c : Checker P) (enabled : Bool) : List (Op P) → Stack → Option Stack
  | [], s => some s
  | _ :: _, [] => none
  | op :: ops, b :: s => (step c enabled b op).bind fun t => run c enabled ops (t ++ s)

structure Part (P : Type) where
  count : Nat
  ops : List (Op P)

/-- A path is represented by its location in the finite tree.
Both children of a fork are mandatory. -/
inductive Plan (P : Type) where
  | stop (p : Part P)
  | next (p : Part P) (child : Plan P)
  | fork (p : Part P) (child0 child1 : Plan P)

def partRun (c : Checker P) (enabled : Bool) (p : Part P) (s : Stack) : Option Stack :=
  if p.ops.length = p.count then run c enabled p.ops s else none

def cut (n : Nat) := max 1 (min 6 (n / 3))

/-- In the Python reference, child 0 receives the suffix of length n − k
and child 1 the prefix of length k. Here the top is at the head. -/
def check (c : Checker P) (angles : Bool) : Plan P → Bool → Stack → Bool
  | .stop p, enabled, s =>
    (partRun c enabled p s).any fun t => t.isEmpty
  | .next p child, enabled, s =>
    (partRun c enabled p s).any fun t => !t.isEmpty && check c angles child angles t
  | .fork p child0 child1, enabled, s =>
    (partRun c enabled p s).any fun t =>
      let k := cut t.length
      let j := t.length - k
      decide (k < t.length) &&
        check c angles child0 angles (t.take j) && check c angles child1 angles (t.drop j)

def accepts (c : Checker P) (angles : Bool) (p : Plan P) : Bool :=
  check c angles p false [full]

/-- Backward invariant. No feasible point lies in a pending box. -/
def Excluded (g : Grid) (x : Chords) (s : Stack) : Prop :=
  ∀ b ∈ s, ¬ Contains g x b

theorem excluded_cons {s : Stack} :
    Excluded g x (b :: s) ↔ ¬ Contains g x b ∧ Excluded g x s := by
  simp [Excluded]

theorem excluded_append {s t : Stack} :
    Excluded g x (s ++ t) ↔ Excluded g x s ∧ Excluded g x t := by
  simp [Excluded, or_imp, forall_and]

theorem excluded_split {highFirst : Bool}
    (hs : Excluded g x (children b i k highFirst)) : ¬ Contains g x b :=
  fun h => (closed_split h i k).elim
    (hs _ (by simp [children, apply_ite (fun s => below b i k ∈ s)]))
    (hs _ (by simp [children, apply_ite (fun s => above b i k ∈ s)]))


theorem stepCore_sound (hc : Sound c g x) (op : Op P)
    {t : Stack} (hr : stepCore c b op = some t) (ht : Excluded g x t) :
    ¬ Contains g x b := by
  cases op <;> simp [stepCore] at hr
  case price w => exact hc.price b w hr.1
  case split => exact excluded_split (hr.2.symm ▸ ht)


theorem angular_sound (hc : Sound c g x) (enabled : Bool) (hb : Contains g x b) :
    ∃ a, angular c enabled b = some a ∧ Contains g x a :=
  match enabled with
  | false => ⟨b, rfl, hb⟩
  | true => hc.angles b hb

theorem step_sound (hc : Sound c g x) (op : Op P) {enabled : Bool}
    {t : Stack} (hr : step c enabled b op = some t) (ht : Excluded g x t) :
    ¬ Contains g x b :=
  fun hb =>
    let ⟨a, ha, ha'⟩ := hc.trim b hb
    let ⟨d, hd, hd'⟩ := angular_sound hc enabled ha'
    stepCore_sound hc (b := d) op (by simpa [step, ha, hd] using hr) ht hd'

theorem passing {s : Option Stack} {f : Stack → Bool} (h : s.any f = true) :
    ∃ t, s = some t ∧ f t = true := by
  cases s <;> simp_all


theorem run_sound (hc : Sound c g x) {enabled : Bool} {t : Stack} :
    ∀ (ops : List (Op P)) (s : Stack),
      run c enabled ops s = some t → Excluded g x t → Excluded g x s
  | [], _, hr, ht => (Option.some.inj hr).symm ▸ ht
  | _ :: _, [], _, _ => by simp [Excluded]
  | op :: ops, b :: s, hr, ht =>
    let ⟨u, hu, hr'⟩ := Option.bind_eq_some_iff.mp hr
    let hx := excluded_append.mp (run_sound hc ops (u ++ s) hr' ht)
    excluded_cons.mpr ⟨step_sound hc op hu hx.1, hx.2⟩

theorem partRun_sound (hc : Sound c g x) {enabled : Bool} {p : Part P}
    {s t : Stack} (hr : partRun c enabled p s = some t) (ht : Excluded g x t) :
    Excluded g x s :=
  let hn : p.ops.length = p.count ∧ run c enabled p.ops s = some t :=
    by simpa [partRun] using hr
  run_sound hc p.ops s hn.2 ht

theorem join {s : Stack} {j : Nat} (h₀ : Excluded g x (s.take j))
    (h₁ : Excluded g x (s.drop j)) : Excluded g x s :=
  List.take_append_drop j s ▸ excluded_append.mpr ⟨h₀, h₁⟩


theorem check_sound (hc : Sound c g x) {angles : Bool} :
    ∀ (p : Plan P) (enabled : Bool) (s : Stack),
      check c angles p enabled s = true → Excluded g x s
  | .stop p, enabled, s, h =>
    let ⟨t, hr, ht⟩ := passing h
    partRun_sound hc hr (by simp [Excluded, List.isEmpty_iff.mp ht])
  | .next p child, enabled, s, h =>
    let ⟨t, hr, ht⟩ := passing h
    partRun_sound hc hr (check_sound hc child angles t ((Bool.and_eq_true ..).mp ht).2)
  | .fork p child0 child1, enabled, s, h =>
    let ⟨t, hr, ht⟩ := passing h
    let i := t.length - cut t.length
    let h01 := (Bool.and_eq_true ..).mp ht
    let h0 := ((Bool.and_eq_true ..).mp h01.1).2
    partRun_sound hc hr (join
      (check_sound hc child0 angles (t.take i) h0)
      (check_sound hc child1 angles (t.drop i) h01.2))

/-- A15 for one root, including the non-grouped case of one terminal part. -/
theorem accepts_sound (hc : Sound c g x) {p : Plan P} {angles : Bool}
    (h : accepts c angles p = true) : ¬ Contains g x full :=
  (excluded_cons.mp (check_sound hc p false [full] h)).1

end T17.Trees
