import T17.IsolatedBoxes
import T17.PackedPilot

/-! C15 isolated equatorial mark. The input table is in paper order.
All 43 marked graphs are checked on the complete closed band. -/
namespace T17.Isolated
noncomputable section
open Labels

def high (s : ℕ) (i j : I) : ℤ :=
  if joins (representative false) i j then 440
  else if edge diagonals i j = true ∧ augmented s i j = true then 350
  else Pilot.high s i j

def fits (s : ℕ) (i j : I) : Prop :=
  let W := (Links.common s i j).toFinset
  i ≠ j → high s i j * 1445000 ≤ (cell i j).hi * 1000 ∧
    ((cell i j).lo * 1000 ≤ Pilot.low false s i j * 1445000 ∨
      (0 < W.card ∧ ((cell i j).lo + 1445000) * Pilot.den s W * 20 ≤
        (W.card : ℤ)^2 * 4356 * 1445000))

instance (s : ℕ) (i j : I) : Decidable (fits s i j) := by unfold fits; infer_instance

def test (s : ℕ) := allPairs fun i j => decide (fits s i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem cells_ok : (patterns false).all test = true := by decide +kernel

variable {Y : Config} {s : ℕ} {m : ℝ} {i j : I}

def isolated (Y : Config) : Prop :=
  ∀ i j, edge diagonals i j = true → joins (representative false) i j = false →
    ip Y i j ≤ 35 / 100

theorem high_bound (hc : capped Y) (he : Pilot.Upper Y s) (hne : i ≠ j)
    (h : hasMark Y false s m) (hu : m ≤ 44/100) (hd : isolated Y) :
    ip Y i j ≤ (high s i j : ℝ) / 1000 :=
  if h₁ : joins (representative false) i j = true then
    have hv := (value_of_joins Y h₁).symm.trans h.2.1
    by simp only [high, if_pos h₁, hv, Int.cast_ofNat]
       exact hu.trans (by norm_num)
  else if h₂ : edge diagonals i j = true ∧ augmented s i j = true then by
    simp only [high, if_neg h₁, if_pos h₂, Int.cast_ofNat]
    exact (hd i j h₂.1 (Bool.eq_false_iff.mpr h₁)).trans (by norm_num)
  else by simpa only [high, if_neg h₁, if_neg h₂] using
    Pilot.high_bound hc he hne h (hu.trans (by norm_num))

theorem in_box (ha : admissible Y) (hc : capped Y) (he : Pilot.Upper Y s)
    (hp : s ∈ patterns false) (h : hasMark Y false s m) (hl : 38/100 ≤ m)
    (hu : m ≤ 44/100) (hd : isolated Y) : boxes (Y ∘ order.symm) :=
  fun i j hij =>
    let hf : fits s i j := of_decide_eq_true (allPairs_sound
      (f := fun a b => decide (fits s a b)) (List.all_eq_true.mp cells_ok s hp) i j)
    let W := (Links.common s i j).toFinset
    let ⟨hh, hlo⟩ := hf hij
    have ht : (0:ℝ) < 1000 := by norm_num
    have hq : (0:ℝ) < 1445000 := by norm_num
    have hh' : (high s i j : ℝ) * 1445000 ≤ (cell i j).hi * (1000:ℝ) := by exact_mod_cast hh
    have hv := Pilot.low_bound (i := i) (j := j) ha h (by simpa [pilotFloor] using hl)
    ⟨hlo.elim
      (fun hw => le_trans ((div_le_div_iff₀ hq ht).mpr (by exact_mod_cast hw)) hv)
      (fun hW => by
        simpa only [Exterior.Box.lower, Int.cast_ofNat] using!
          Pilot.cs_ok (i := i) (j := j) (l := (cell i j).lo) (q := (1445000:ℤ))
            ha h.1 hc (by decide) W (fun _ h' => List.mem_toFinset.mp h') hW.1 hW.2),
     (high_bound hc he hij h hu hd).trans ((div_le_div_iff₀ ht hq).mpr hh')⟩

end
end T17.Isolated
