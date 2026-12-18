import T17.TreeGroupData

/-!
All grouped roots use the same table library as the C16 pilots. There is
no distinguished added edge at a grouped root. Only the upper cap 0.65
applies to every diagonal. The next contraction chooses viable marks.
-/
namespace T17.Maximum

open T17.Labels T17.Packed T17.V34Batch CAP

noncomputable section

variable {r : Row} {Y : Config} {s : ℕ} {i j : Vertex}

def lowUnits (s : ℕ) (i j : Vertex) : ℤ :=
  if augmented s i j then 330 else -1000

def fits (s : ℕ) (i j : Vertex) (I : Interval) : Prop :=
  let W := (Links.common s i j).toFinset
  i ≠ j ∧ 0 < I.m ∧ 0 < I.n ∧ Pilot.high s i j * I.n ≤ I.h * 1000 ∧
    (I.l * 1000 ≤ lowUnits s i j * I.m ∨
      (0 < W.card ∧ (I.l + I.m) * Pilot.den s W * 20 ≤ (W.card : ℤ)^2 * 4356 * I.m))

instance (s : ℕ) (i j : Vertex) (I : Interval) : Decidable (fits s i j I) := by
  unfold fits
  infer_instance

def covers (s w : ℕ) := decide (∀ p : Trees.Pair, fits s (unpair p).1 (unpair p).2
  (bounds (Fin.ofNat 10 (slot 4 w p.val))))

def rootTest (r : Row) := frcN (word r) (covers r.additions)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem all_roots : targets.all rootTest = true := by decide +kernel

end
end T17.Maximum
