import T17.SeparationJoin1
import T17.SeparationJoin2
import T17.SeparationJoin3

/-!
C03, the upper bound. The kernel checks all four successive pair bounds.
No graph, minimizer, or auxiliary assumption beyond stationarity and the
energy ceiling is required.
-/
namespace T17

theorem C03_bands : Separation.UpperBands where
  first := by
    rw [show (0.78:ℝ) = 39/50 by norm_num, show (0.82:ℝ) = 41/50 by norm_num]
    exact ⟨Separation.Band1.witness, Separation.Band1.completion, Separation.Sign1.reduced⟩
  second := by
    rw [show (0.754:ℝ) = 377/500 by norm_num, show (0.78:ℝ) = 39/50 by norm_num]
    exact ⟨Separation.Band2.witness, Separation.Band2.completion, Separation.Sign2.reduced⟩
  third := by
    rw [show (0.734:ℝ) = 367/500 by norm_num, show (0.754:ℝ) = 377/500 by norm_num]
    exact ⟨Separation.Band3.witness, Separation.Band3.completion, Separation.Sign3.reduced⟩

theorem C03_strict {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (hu : energy Y ≤ 106.05040484) : ∀ i j, i ≠ j → gram Y i j < 0.734 :=
  Separation.cap_of_bands ha hs hu C03_bands

theorem C03_cap {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (hu : energy Y ≤ 106.05040484) : ∀ i j, i ≠ j → gram Y i j ≤ 0.734 :=
  fun i j hij => (C03_strict ha hs hu i j hij).le

end T17

