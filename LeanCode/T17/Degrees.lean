import T17.CountCoefficients
import T17.Frame

/-! Threshold .33 and the padded classes at a distinguished point in C05. -/
noncomputable section
namespace T17.Counts
open Finset

def neighbors (Y : Config) (i : Fin 17) : Finset (Fin 17) :=
  (univ.erase i).filter fun j => 0.33 ≤ gram Y i j

def degree (Y : Config) (i : Fin 17) := (neighbors Y i).card

theorem mem_neighbors {Y : Config} {i j : Fin 17} :
    j ∈ neighbors Y i ↔ j ≠ i ∧ 0.33 ≤ gram Y i j := by
  simp [neighbors]

structure PoleTests (Y : Config) : Prop where
  low : ∀ i (A : Finset (Fin 17)), i ∉ A → A.card = 3 →
    (∀ j, j ≠ i → j ∉ A → gram Y i j ≤ 0.35) → lowScore ≤ energy Y
  high : ∀ i (A : Finset (Fin 17)), i ∉ A → A.card = 7 →
    (∀ j ∈ A, 0.33 ≤ gram Y i j) → highScore ≤ energy Y

theorem degree_lower {Y : Config} (ht : PoleTests Y) (hu : energy Y < U)
    (i : Fin 17) : 4 ≤ degree Y i :=
  le_of_not_gt fun h =>
    have hlo : (neighbors Y i).card ≤ 3 := Nat.le_of_lt_succ h
    have hsub : neighbors Y i ⊆ univ.erase i := filter_subset _ _
    have hsize : 3 ≤ (univ.erase i).card := by simp
    let ⟨A, ha, hb, hn⟩ := exists_subsuperset_card_eq hsub hlo hsize
    have hp := ht.low i A (fun e => notMem_erase i univ (hb e)) hn fun j hj hjA =>
      le_trans (le_of_not_ge (fun hv => hjA (ha (mem_neighbors.mpr ⟨hj, hv⟩)))) (by norm_num)
    by linarith only [low_margin, hp, hu]

theorem degree_upper {Y : Config} (ht : PoleTests Y) (hu : energy Y < U)
    (i : Fin 17) : degree Y i ≤ 6 :=
  le_of_not_gt fun h =>
    have hhi : 7 ≤ (neighbors Y i).card := h
    let ⟨A, _, hb, hn⟩ := exists_subsuperset_card_eq (empty_subset (neighbors Y i))
      (by simp) hhi
    have hp := ht.high i A (fun e => (mem_neighbors.mp (hb e)).1 rfl) hn
      (fun _ hj => (mem_neighbors.mp (hb hj)).2)
    by linarith only [high_margin, hp, hu]

def sumDeg (Y : Config) : ℕ := ∑ i, degree Y i
def nDeg (Y : Config) (k : ℕ) := (univ.filter fun i => degree Y i = k).card
def wedges (Y : Config) := ∑ i, (degree Y i).choose 2

theorem pointwise {d : ℕ} (hl : 4 ≤ d) (hu : d ≤ 6) :
    d.choose 2 + 15 = 5*d + (if d = 4 then 1 else 0) ∧
    d + (if d = 4 then 1 else 0) = 5 + (if d = 6 then 1 else 0) :=
  (show d = 4 ∨ d = 5 ∨ d = 6 by omega).elim
    (fun h => by simp [h, Nat.choose])
    (fun h => h.elim (fun e => by simp [e, Nat.choose]) (fun e => by simp [e, Nat.choose]))


structure Degrees (Y : Config) : Prop where
  lower : ∀ i, 4 ≤ degree Y i
  upper : ∀ i, degree Y i ≤ 6

theorem valid_degrees {Y : Config} (ht : PoleTests Y) (hu : energy Y < U) : Degrees Y :=
  ⟨degree_lower ht hu, degree_upper ht hu⟩

theorem degree_counts {Y : Config} (hd : Degrees Y) :
    wedges Y + 255 = 5 * sumDeg Y + nDeg Y 4 ∧
    sumDeg Y + nDeg Y 4 = 85 + nDeg Y 6 :=
  have h := fun i => pointwise (hd.lower i) (hd.upper i)
  ⟨by simpa [wedges, nDeg, sumDeg, sum_add_distrib, ← mul_sum]
     using sum_congr (s₁ := univ) rfl (fun i _ => (h i).1),
   by simpa [nDeg, sumDeg, sum_add_distrib]
     using sum_congr (s₁ := univ) rfl (fun i _ => (h i).2)⟩

/-- Euler's formula, written with c−1 extra components and the sum of
    excess lengths of nontriangular faces. -/
structure DrawingStats (Y : Config) where
  edges : ℕ
  triangles : ℕ
  extraComponents : ℕ
  excess : ℕ
  twice : sumDeg Y = 2 * edges
  incidence : 3 * triangles ≤ 2 * edges
  euler : triangles + 60 = 2 * edges + 8 * extraComponents + excess

structure CountTests {Y : Config} (s : DrawingStats Y) : Prop where
  first : trialH (energy Y) s.edges s.triangles (wedges Y)
  second : trialv (energy Y) s.edges s.triangles (wedges Y)

structure Reduced {Y : Config} (s : DrawingStats Y) : Prop where
  connected : s.extraComponents = 0
  triQuad : s.excess = 0
  minEdges : 39 ≤ s.edges
  maxEdges : s.edges ≤ 45
  maxFour : nDeg Y 4 ≤ 8

theorem reduce {Y : Config} (hu : energy Y < U) (hd : Degrees Y)
    (s : DrawingStats Y) (ht : CountTests s) : Reduced s :=
  have hn : nDeg Y 4 ≤ 17 := by
    simpa only [nDeg, card_univ, Fintype.card_fin] using
      (card_filter_le (s := (univ : Finset (Fin 17))) (p := fun i => degree Y i = 4))
  have hs := degree_counts hd
  have h₀ : 68 ≤ sumDeg Y := by
    simpa [sumDeg] using sum_le_sum (s := univ) (fun i _ => hd.lower i)
  have he := s.twice
  have hi := s.incidence
  have hf := s.euler
  have hm : (34 : ℝ) ≤ s.edges := by exact_mod_cast (show 34 ≤ s.edges by omega)
  have hv : (wedges Y : ℝ) - 10*s.edges + 255 ≤ 17 := by
    linarith only [show (wedges Y : ℝ) + 255 ≤ 10*s.edges + 17 by
      exact_mod_cast (show wedges Y + 255 ≤ 10*s.edges + 17 by omega)]
  have hk := defect_lt_one hu hm hv ht.first
  have hl := count_lt_nine hu (Nat.cast_nonneg _) ht.second
  have h₁ : s.triangles + 60 < 2 * s.edges + 1 := by
    exact_mod_cast (show (s.triangles : ℝ) + 60 < 2*s.edges + 1 by linarith only [hk])
  have h₂ : wedges Y + 255 < 10*s.edges + 9 := by
    exact_mod_cast (show (wedges Y : ℝ) + 255 < 10*s.edges + 9 by linarith only [hl])
  ⟨by omega, by omega, by omega, by omega, by omega⟩

end T17.Counts

