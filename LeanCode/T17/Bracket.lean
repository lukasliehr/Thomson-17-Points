import T17.Basic
import T17.HeightDefs
import T17.BracketJets
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Darboux

/-!
# The numerical height and energy bounds in C01
The real expression `Trial` represents the contribution of the different kinds
of pairs in the pentagonal family. The kernel checks real bounds via the
Lean4CAP operations and derivative rules proved in `BracketJets`.
-/
noncomputable section
namespace T17
open CAP.Interval Radical

def Trial (h : ℝ) : ℝ := ringEnergy (h^2) h (Real.sqrt (1-h^2))

namespace Radical

def firstCos : Expr := ((5 : Expr).sqrt - 1) / 4
def secondCos : Expr := -(1 + (5 : Expr).sqrt) / 4
def potential (t : Expr) : Expr := ((2 - 2*t).sqrt)⁻¹
def radius : Expr := (1 - Expr.var * Expr.var).sqrt

def exprEnergy : Expr :=
  let h := Expr.var
  let z := h*h
  let r := radius
  let a := firstCos
  let b := secondCos
  1/2 + 10*potential 0 + 5*(potential a + potential b) + 10*(potential h + potential (-h)) +
  10*(potential (a + (1-a)*z) + potential (b + (1-b)*z)) + 5*potential (1-2*z) +
  10*(potential (a - (1+a)*z) + potential (b - (1+b)*z)) +
  20*(potential (-a*r) + potential (-b*r)) + 10*potential (-r)

theorem exprEnergy_eq : exprEnergy.eval = Trial :=
  funext fun x => by simp [exprEnergy, radius, potential, firstCos, secondCos,
                            Trial, ringEnergy, coul, c₁, c₂, sq,
                            eval_nat 0, eval_nat 1, eval_nat 2, eval_nat 4,
                            eval_nat 5, eval_nat 10, eval_nat 20]

def N : ℕ :=
  60955759905548077721143918615883496112699926270501562746609554350976018193881775604959487283830663489325383
def M : ℕ :=
  1060504048286187047697239593622804909821270227426255477361700844476932388188128570602309283063754906917

def low : Ball := ratB p B N (10^107)
def high : Ball := ratB p B (N+3) (10^107)
def broad : Ball := hullB p B (N / 10) (10^106)
def eLow : Ball := ratB p B M (10^100)
def eHigh : Ball := ratB p B (M+1) (10^100)

theorem low_mem : Contains low H := by
  convert! ratB_sound p B N (10^107) using 1
  norm_num [H, N]

theorem high_mem : Contains high (H + 3 / 10^107) := by
  convert! ratB_sound p B (N+3) (10^107) using 1
  norm_num [H, N]

theorem broad_mem {h : ℝ} (hh : h ∈ Set.Icc H (H + 3 / 10^107)) :
    Contains broad h :=
  hullB_sound p B (N/10) (10^106)
    (le_trans (by norm_num [N,H]) hh.1)
    (le_trans hh.2 (by norm_num [N,H]))

theorem eLow_mem : Contains eLow E₀ :=
  (show E₀ = (M : ℝ) / ((10^100 : ℕ) : ℝ) by norm_num [M,E₀]).symm ▸
    ratB_sound p B M (10^100)

theorem eHigh_mem : Contains eHigh (E₀ + 1 / 10^100) :=
  (show E₀ + 1 / 10^100 = ((M+1 : ℕ) : ℝ) / ((10^100 : ℕ) : ℝ) by norm_num [M,E₀]).symm ▸
    ratB_sound p B (M+1) (10^100)

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

theorem lo_certificate : negB B (exprEnergy.jet low).slope = true := by decide +kernel
theorem hi_certificate : posB B (exprEnergy.jet high).slope = true := by decide +kernel
theorem all_certificate : (exprEnergy.jet broad).slope.2.2 = true := by decide +kernel
theorem energy_lo_certificate :
    posB B (fsub B (exprEnergy.jet broad).value eLow) = true := by decide +kernel
theorem energy_hi_certificate :
    posB B (fsub B eHigh (exprEnergy.jet broad).value) = true := by decide +kernel
end Radical

theorem C01_deriv_lo : deriv Trial H < 0 :=
  exprEnergy_eq ▸ negB_sound
    (exprEnergy.derivative low_mem (Bool.and_eq_true_iff.mp lo_certificate).1).2 lo_certificate

theorem C01_deriv_hi : 0 < deriv Trial (H + 3 / 10^107) :=
  exprEnergy_eq ▸ posB_sound
    (exprEnergy.derivative high_mem (Bool.and_eq_true_iff.mp hi_certificate).1).2 hi_certificate

theorem C01_diff {h : ℝ} (hh : h ∈ Set.Icc H (H + 3 / 10^107)) :
    DifferentiableAt ℝ Trial h :=
  exprEnergy_eq ▸ (exprEnergy.derivative (broad_mem hh) all_certificate).1

theorem C01_energy {h : ℝ} (hh : h ∈ Set.Icc H (H + 3 / 10^107)) :
    E₀ < Trial h ∧ Trial h < E₀ + 1 / 10^100 :=
  let ⟨hv, _⟩ := exprEnergy.sound (broad_mem hh)
  have hb : E₀ < exprEnergy.eval h ∧ exprEnergy.eval h < E₀ + 1 / 10^100 :=
    ⟨sub_pos.mp (posB_sound (fsub_sound hv eLow_mem) energy_lo_certificate),
     sub_pos.mp (posB_sound (fsub_sound eHigh_mem hv) energy_hi_certificate)⟩
  exprEnergy_eq ▸ hb

theorem C01_ceiling : E₀ + 1 / 10^100 < U := by norm_num [E₀,U]

theorem C01_domain {h : ℝ} (hh : h ∈ Set.Icc H (H + 3 / 10^107)) :
    h ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num [H]) hh.1, lt_of_le_of_lt hh.2 (by norm_num [H])⟩

theorem C01_local_interval {h : ℝ} (hh : h ∈ Set.Icc H (H + 3 / 10^107)) :
    h ∈ Set.Icc ((609557599055 : ℝ) / 10^12) (609557599056 / 10^12) :=
  ⟨le_trans (by norm_num [H]) hh.1, le_trans hh.2 (by norm_num [H])⟩

/-- No assumption about the continuity of the derivative is needed. -/
theorem C01_critical_trial :
    ∃ h ∈ Set.Ioo H (H + 3 / 10^107), HasDerivAt Trial 0 h :=
  let ⟨h, hh, hz⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt
    (f := Trial) (f' := deriv Trial) (by norm_num)
    (fun _ hx => (C01_diff hx).hasDerivAt.hasDerivWithinAt) C01_deriv_lo C01_deriv_hi
  ⟨h, hh, (C01_diff (Set.Ioo_subset_Icc_self hh)).hasDerivAt.congr_deriv hz⟩

end T17
