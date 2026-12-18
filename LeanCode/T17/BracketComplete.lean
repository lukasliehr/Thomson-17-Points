import T17.BracketReference
import T17.HeightEnergy

/-!
# From the ring energy formula to the height certificate
The energy identity from A02 is needed only on the open unit interval.
-/
noncomputable section
namespace T17
open scoped Topology

theorem C01_near {h : ℝ} (hh : h ∈ Set.Icc H (H + 3 / 10^107)) :
    F =ᶠ[𝓝 h] Trial :=
  let hu := C01_domain hh
  Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Set.Ioo 0 1, Ioo_mem_nhds hu.1 hu.2, fun _ hx => F_eq_ringEnergy hx⟩

theorem C01_endpoints :
    deriv F H < 0 ∧ 0 < deriv F (H + 3 / 10^107) :=
  have hl : H ≤ H + 3 / 10^107 := by norm_num
  ⟨(C01_near ⟨le_rfl, hl⟩).deriv_eq.trans_lt C01_deriv_lo,
    C01_deriv_hi.trans_eq (C01_near ⟨hl, le_rfl⟩).deriv_eq.symm⟩

theorem C01_energy_F {h : ℝ} (hh : h ∈ Set.Icc H (H + 3 / 10^107)) :
    E₀ < F h ∧ F h < E₀ + 1 / 10^100 :=
  (C01_near hh).eq_of_nhds.symm ▸ C01_energy hh

/-- Existential part of the critical point assertion, with both narrow brackets. -/
theorem C01_critical :
    ∃ h, critical h ∧ H < h ∧ h < H + 3 / 10^107 ∧ E₀ < F h ∧ F h < E₀ + 1 / 10^100 :=
  let ⟨h, hh, hd⟩ := C01_critical_trial
  let hc := Set.Ioo_subset_Icc_self hh
  ⟨h, ⟨C01_domain hc, hd.congr_of_eventuallyEq (C01_near hc)⟩,
    hh.1, hh.2, C01_energy_F hc⟩

end T17
