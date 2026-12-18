import T17.InnerComplete
import T17.Rigidity
import T17.Factor
import T17.HeightUnique
import T17.SeparationCap
import T17.LabelsLarge
import T17.Symmetry

/-!
# From the graph exclusions and the two remaining energy estimates to the global theorem

This file binds each unresolved input as a hypothesis. No proposition about the
external verifier, the server, or the validity of an executable is used here.
-/
noncomputable section
namespace T17
open scoped RealInnerProductSpace
open Labels

def cap734 (Y : Config) : Prop := ∀ i j, i ≠ j → gram Y i j ≤ 0.734

theorem cap_diagonal {Y : Config} (hc : cap734 Y) : below Y (734/1000) :=
  fun i j he =>
    have hij : i ≠ j := fun h => by simp [h, no_loop] at he
    have hi := hc _ _ (order.symm.injective.ne hij)
    hi.trans_eq (by norm_num)

theorem congruent_perm (Y : Config) (σ : Equiv.Perm (Fin 17)) : congruent (Y ∘ σ) Y :=
  ⟨LinearIsometryEquiv.refl ℝ V, σ, fun _ => rfl⟩

theorem minimize_perm {Y : Config} (hy : minimizes Y) (σ : Equiv.Perm (Fin 17)) :
    minimizes (Y ∘ σ) :=
  have hp := congruent_perm Y σ
  ⟨admissible_congruent hp hy.1, fun Z hz => (energy_congruent hp).trans_le (hy.2 Z hz)⟩

theorem unperm {Y P : Config} {σ : Equiv.Perm (Fin 17)}
    (h : congruent (Y ∘ σ) P) : congruent Y P :=
  let ⟨g, τ, e⟩ := h
  ⟨g, σ.symm.trans τ, fun i => (congrArg Y (σ.apply_symm_apply i)).symm.trans (e (σ.symm i))⟩

/-- Exact remaining energy and graph obligations for a global competitor.
The route to the 33 records includes geometric and enumeration arguments. -/
structure Exclusions : Prop where
  graphs : ∀ Y, minimizes Y → stationary Y → energy Y < U → cap734 Y → forwarded Y
  large : ∀ Y, minimizes Y → stationary Y → energy Y < U → cap734 Y → LargeCases Y
  exterior : ∀ Y, minimizes Y → stationary Y → energy Y < U → cap734 Y →
    ∀ r ∈ targets, realizes Y r.additions → below Y (40/100) →
    0.302^2 < gapSq (gram Y) referenceTable → 106.050406066385725208 ≤ energy Y

theorem minimizer_congruent (checks : Exclusions) {h : ℝ} (hc : critical h)
    (hh : h ∈ Set.Icc H (H + 3/10^107)) {Y : Config} (hy : minimizes Y) :
    congruent Y (X h) :=
  have hb : LocalBounds (X h) := Factor.localBounds (C01_local_interval hh)
  have hs := stationary_of_minimizes hy
  have hu := (hy.2 (X h) (X_admissible hc.1)).trans_lt ((C01_energy_F hh).2.trans C01_ceiling)
  have hcap : cap734 Y := C03_cap hy.1 hs (hu.le.trans (by norm_num [U]))
  let ⟨r, hr, σ, hyr⟩ := A16 (checks.graphs Y hy hs hu hcap)
  let Z := Y ∘ σ
  have hz := minimize_perm hy σ
  have hzs := stationary_of_minimizes hz
  have hzu : energy Z < U := (energy_congruent (congruent_perm Y σ)).trans_lt hu
  have hzb : cap734 Z := fun i j hij => hcap _ _ (σ.injective.ne hij)
  have hm := A19 hr hyr (cap_diagonal hzb) (checks.large Z hz hzs hzu hzb)
  unperm (σ := σ) (small_max hc hh hb hz (C13 hz.1 hzb)
    (checks.exterior Z hz hzs hzu hzb r hr hyr hm))

/-- A21. A trial configuration, one actual minimizer and congruence invariance
suffice to prove both directions of the equality characterization. -/
theorem global_comparison (checks : Exclusions) {h : ℝ} (hc : critical h)
    (hh : h ∈ Set.Icc H (H + 3/10^107)) (Y : Config) (hy : admissible Y) :
    F h ≤ energy Y ∧ (energy Y = F h ↔ congruent Y (X h)) :=
  let ⟨M, hM⟩ := exists_minimizer (X h) (X_admissible hc.1)
  have he : energy M = F h := energy_congruent (minimizer_congruent checks hc hh hM)
  have hl : ∀ Z, admissible Z → F h ≤ energy Z := fun Z hz => he.symm.trans_le (hM.2 Z hz)
  ⟨hl Y hy, fun eq => minimizer_congruent checks hc hh
    ⟨hy, fun Z hz => eq.trans_le (hl Z hz)⟩, fun hcon => energy_congruent hcon⟩

def HullConclusion (h : ℝ) : Prop :=
  ((faces h).filter fun S => S.card = 2).card = 45 ∧
  ((faces h).filter fun S => S.card = 3).card = 30 ∧
  ∀ S ∈ faces h, S.card ≤ 3

end T17

