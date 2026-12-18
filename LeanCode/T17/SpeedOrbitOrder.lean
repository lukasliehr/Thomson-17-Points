import T17.SpeedOrbit

/-! Ordered bits used to select a representative of each orbit of label
permutations. A strict interval comparison certifies an impossible order. -/

noncomputable section
namespace T17.Speed.Orbit
open T17.Labels T17.Trees T17.GroupRun

structure Test where
  atPair : Trees.Pair
  cut : Cut
  high : Bool

structure Move where
  p : Code
  targets : List Trees.Pair

structure Guide where
  probes : List Test
  moves : List Move

def pairOK (r : Row) (p : Code) (a b : Trees.Pair) : Bool :=
  let i := Packed.unpair a
  let j := Packed.unpair b
  joins j (p.fn i.1) (p.fn i.2) &&
  Nat.beq (CAP.slot 4 (Maximum.word r) a.val) (CAP.slot 4 (Maximum.word r) b.val)

def matched (r : Row) (p : Code) : List Test → List Trees.Pair → Bool
  | [], [] => true
  | a :: xs, b :: ys => pairOK r p a.atPair b && matched r p xs ys
  | _, _ => false

def Ready (d : Data) (o : Guide) :=
  (o.moves.all fun t => valid d.row t.p && matched d.row t.p o.probes t.targets) = true

def passes (G : Grid) (x : Chords) (p : Test) :=
  if p.high then G p.atPair p.cut ≤ x p.atPair else x p.atPair ≤ G p.atPair p.cut

open scoped Classical in
def digit (G : Grid) (x : Chords) (p : Test) : ℕ := if passes G x p then 0 else 1

def score (G : Grid) (x : Chords) : List Test → ℕ
  | [] => 0
  | p :: l => digit G x p * 2^l.length + score G x l

def mustFail (a : Test) (b : Box) : Bool :=
  if a.high then decide ((b a.atPair).2 < a.cut) else decide (a.cut < (b a.atPair).1)

def mustPass (a : Test) (q : Trees.Pair) (b : Box) : Bool :=
  if a.high then decide (a.cut ≤ (b q).1) else decide ((b q).2 ≤ a.cut)

def dominates (b : Box) : List Test → List Trees.Pair → Bool
  | t :: ts, q :: qs =>
    if t.atPair == q then dominates b ts qs
    else (mustFail t b && mustPass t q b) || ((mustFail t b || mustPass t q b) && dominates b ts qs)
  | _, _ => false

def xx (Y : Config) := Packed.chords (Y ∘ order.symm)

theorem size (G : Grid) (x : Chords) : ∀ ts, score G x ts < 2^ts.length
  | [] => by simp [score]
  | t :: ts => by
    rw [score, List.length_cons, pow_succ]
    have ht := size G x ts
    unfold digit
    split <;> simp <;> omega

theorem grid_strict (u : Fast.Job) (p : Trees.Pair) : StrictMono (u.grid p) := by
  have hw : ∀ a : Fin 10, V34Batch.a a < V34Batch.b a := by decide +kernel
  intro i j hij
  simp only [Fast.Job.grid, Packed.Bern.gridAt, Packed.Bern.endpoint]
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr
    (add_lt_add_right (mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hij) (sub_pos.mpr (hw _))) _))
    (by norm_num [Packed.Bern.D])

theorem chord_pair (Y : Config) (i j : Vertex) {p : Trees.Pair} (h : joins (Packed.unpair p) i j = true) :
    xx Y p = ‖Y (order.symm i) - Y (order.symm j)‖ := by
  rcases (joins_iff _ _ _).mp h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · simp only [xx, Packed.chords, Function.comp_apply, h1,h2]
  · simp only [xx, Packed.chords, Function.comp_apply, h1,h2, norm_sub_rev]

theorem oriented {r : Row} {p : Code} {a b : Trees.Pair} (hr : r ∈ targets)
    (h : valid r p = true) (he : pairOK r p a b = true) (Y : Config) :
    (Maximum.job r hr).grid a = (Maximum.job r hr).grid b ∧ xx (Y ∘ perm h) a = xx Y b := by
  have hp := Bool.and_eq_true_iff.mp he
  have hc : (Maximum.job r hr).cell a = (Maximum.job r hr).cell b :=
    Fin.ext (Nat.eq_of_beq_eq_true hp.2)
  refine ⟨funext fun k => by rw [Fast.Job.grid, Fast.Job.grid, hc], ?_⟩
  have h₁ : joins (Packed.unpair b) (p.fn (Packed.unpair a).1) (p.fn (Packed.unpair a).2) = true :=
    hp.1
  rw [chord_pair Y _ _ h₁]
  simp only [xx, Packed.chords, perm, pull, Function.comp_apply, Equiv.trans_apply,
    Equiv.apply_symm_apply,Equiv.symm_symm]
  rfl

end T17.Speed.Orbit

