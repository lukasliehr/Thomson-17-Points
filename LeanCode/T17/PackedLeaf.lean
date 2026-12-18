import T17.PackedEnergy
import T17.Trees

/-!
A14 and A15 together. One price payload contains the integer factors and
one relative minimum index per label pair. The proof checks all 136 pair
contributions at once and deducts one trace, then propagates the strict
bound through an ordinary tree or an arbitrary grouped plan.
-/
namespace T17.Packed

open Trees CAP Finset

noncomputable section

/-- Lexicographic order (0,1), (0,2), …, (15,16). -/
def index (i j : Label) : Pair :=
  ⟨(i.val * (33 - i.val) / 2 + j.val - i.val - 1) % 136, Nat.mod_lt _ (by decide)⟩

def unpair (p : Pair) : Label × Label :=
  ((List.finRange 17).flatMap fun i =>
    ((List.finRange 17).filter fun j => i < j).map (i, ·))[p.val]!

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem unpair_index : ∀ i j : Label, i < j → unpair (index i j) = (i,j) := by
  decide +kernel

def chords (Y : Config) : Chords :=
  fun p => ‖Y (unpair p).1 - Y (unpair p).2‖

theorem chords_index (Y : Config) {i j : Label} (h : i < j) :
    chords Y (index i j) = ‖Y i - Y j‖ := by
  simp [chords, unpair_index i j h]

variable {L : ℕ}

structure Table (L : ℕ) where
  rows : ℕ
  coeff : Pair → ℕ → Option (Fin L) → ℤ
  column : Pair → Option (Fin L) → ℤ

def Table.size (A : Table L) := 32 * A.rows

def Table.start (A : Table L) (b : Box) (p : Pair) := (b p).1.val * A.rows

def Table.count (A : Table L) (b : Box) (p : Pair) :=
  ((b p).2.val - (b p).1.val) * A.rows

def Table.eval (A : Table L) (p : Pair) (w : Option (Fin L) → ℤ) : ℤ :=
  2^62 * (ones 64 A.size : ℤ) + ∑ k, w k * A.column p k

/-- Separate the expensive and reusable table proof from the millions
of much cheaper leaf checks. -/
structure Table.Sound (A : Table L) (g : Grid) : Prop where
  bound : ∀ p j, j < A.size → ∀ k, |A.coeff p j k| ≤ 2^28
  columns : ∀ p, A.column p = col A.size (A.coeff p)
  approx : ∀ p (l h : Cut), l < h → ∀ r, g p l ≤ r → r ≤ g p h →
    Nonempty (Interpolation (A.coeff p) (l.val * A.rows)
      ((h.val - l.val) * A.rows) (ratios L r))

structure Witness (L : ℕ) where
  factors : Factors L
  hint : Pair → ℕ

def partOK (A : Table L) (b : Box) (p : Pair) (w : Option (Fin L) → ℤ)
    (hint : ℕ) : Bool :=
  decide ((b p).1 < (b p).2) && decide (∑ k, |w k| < 2^34) &&
    rowOK A.size (A.start b p) (A.count b p) hint (A.eval p w)

def partValue (A : Table L) (b : Box) (p : Pair) (w : Option (Fin L) → ℤ)
    (hint : ℕ) : ℤ :=
  lower (A.eval p w) (A.start b p) hint + loss w

def pairValue (A : Table L) (b : Box) (W : Witness L) (i j : Label) : ℤ :=
  partValue A b (index i j) (multipliers W.factors i j) (W.hint (index i j))

def leaf (A : Table L) (b : Box) (W : Witness L) : Bool :=
  decide (∀ i j : Label, i < j →
    partOK A b (index i j) (multipliers W.factors i j) (W.hint (index i j)) = true) &&
  decide (106050404829 * 2^56 < numerator W.factors (pairValue A b W) * 10^9)

variable {A : Table L} {Y : Config} {g : Grid} {b : Box}

theorem eval_eq (hA : A.Sound g) (p : Pair) (w : Option (Fin L) → ℤ) :
    A.eval p w = combined A.size (A.coeff p) w := by
  simp only [Table.eval, hA.columns, combined]

theorem partOK_sound (hA : A.Sound g) (hb : Contains g (chords Y) b)
    (p : Pair) (w : Option (Fin L) → ℤ) (hint : ℕ)
    (h : partOK A b p w hint = true) :
    (partValue A b p w hint : ℝ) ≤ 2^26 * ∑ k, (w k : ℝ) * ratios L (chords Y p) k := by
  simp only [partOK, Bool.and_eq_true, decide_eq_true_eq, eval_eq hA] at h
  exact (hA.approx p _ _ h.1.1 _ (hb p).1 (hb p).2).elim fun interp =>
    by simpa only [partValue, eval_eq hA, Table.start] using
      point_bound interp ⟨hA.bound p, h.1.2⟩ h.2

theorem leaf_sound (hL : L ≤ 8) (hA : A.Sound g) (hy : admissible Y)
    (hb : Contains g (chords Y) b) {W : Witness L} (h : leaf A b W = true) :
    U < energy Y := by
  simp only [leaf, Bool.and_eq_true, decide_eq_true_eq] at h
  exact energy_leaf hy hL (fun i j hij => by
    simpa only [pairValue, chords_index Y hij] using
      partOK_sound hA hb _ _ _ (h.1 i j hij)) h.2

/-- A contraction retains the given feasible point in every visited box. -/
def Retains (g : Grid) (x : Chords) (f : Box → Option Box) :=
  ∀ b, Contains g x b → ∃ a, f b = some a ∧ Contains g x a

theorem retains_id (g : Grid) (x : Chords) : Retains g x some := fun b h => ⟨b, rfl, h⟩

/-- Combined implication for every grouped plan, including the subsidiaries
of an initial fragment and their deferred angular contractions. -/
theorem grouped_bound (hL : L ≤ 8) (hA : A.Sound g) (hy : admissible Y)
    (hb : Contains g (chords Y) full) {trim angular : Box → Option Box}
    (ht : Retains g (chords Y) trim) (ha : Retains g (chords Y) angular)
    {angles : Bool} {p : Plan (Witness L)}
    (h : accepts ⟨trim, angular, leaf A⟩ angles p = true) : U < energy Y :=
  by_contra fun hn => accepts_sound
    (c := ⟨trim, angular, leaf A⟩) (g := g) (x := chords Y)
    ⟨ht, ha, fun _ _ h' hb' => hn (leaf_sound hL hA hy hb' h')⟩ h hb

theorem ordinary_bound (hL : L ≤ 8) (hA : A.Sound g) (hy : admissible Y)
    (hb : Contains g (chords Y) full) {part : Trees.Part (Witness L)}
    (h : accepts (ordinary (leaf A)) false (.stop part) = true) :
    U < energy Y :=
  grouped_bound hL hA hy hb (retains_id _ _) (retains_id _ _) h

end
end T17.Packed
