import T17.DrawCommon
import T17.DrawPerturb
import T17.MapCorners

open T17.Drawing T17.Counts Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace T17.Draw

variable {Y : Config} {i j k l : L}

def Two (Y : Config) (i j k l : L) : Prop :=
  Adj Y i j ∧ Adj Y k l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

def Three (Y : Config) (i j k l : L) : Prop :=
  Adj Y i j ∧ Adj Y i k ∧ Adj Y j k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l

/-- An auxiliary realization with a generic apex. Incidence is always that
of the original threshold graph. -/
structure Seed (Y : Config) where
  Z : Config
  pair : ∀ i j, i ≠ j → vol apex (Z i) (Z j) ≠ 0
  triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → vol (Z i) (Z j) (Z k) ≠ 0
  two : ∀ i j k l, Two Y i j k l → Apart (Z i) (Z j) (-Z k) (-Z l)
  three : ∀ i j k l, Three Y i j k l → Apart (Z i) (Z j) (Z k) (-Z l)
  keeps : ∀ i j k, 0 < vol (Y i) (Y j) (Y k) → 0 < vol (Z i) (Z j) (Z k)

theorem adj_ne (h : Adj Y i j) : i ≠ j := (mem_neighbors.mp h).1.symm
theorem adj_bound (h : Adj Y i j) : 0.33 ≤ gram Y i j := (mem_neighbors.mp h).2
theorem back (h : Adj Y i j) : Adj Y j i :=
  mem_neighbors.mpr ⟨adj_ne h, (adj_bound h).trans_eq (Separation.gram_symm _ _ _)⟩

theorem flat_pair {x y : V} (hx : ‖x‖ = 1) (hxy : 0.33 ≤ ⟪x,y⟫)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a • x + b • y = 0) : a+b = 0 := by
  have he' := congrArg (fun v : V => ⟪x,v⟫) he
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hx,inner_zero_right] at he'
  linarith [mul_le_mul_of_nonneg_left hxy hb]

theorem two_apart (hy : admissible Y) (hs : stationary Y) (hu : energy Y ≤ 106.05040484)
    (h : Two Y i j k l) : Apart (Y i) (Y j) (-Y k) (-Y l) := by
  intro a b c d ha hb hc hd hpos he
  have e : a • Y i + b • Y j = c • Y k + d • Y l := by
    simpa only [smul_neg,← sub_eq_add_neg,sub_sub,sub_eq_zero] using he
  exact
    let ⟨h₁,h₂,hik,hil,hjk,hjl⟩ := h
    have hp : 0 < a+b :=
      lt_of_not_ge fun z =>
        have ha' : a = 0 := by linarith
        have hb' : b = 0 := by linarith
        have hf := flat_pair (hy.2 k) (adj_bound h₂) hc hd
          (by rw [← e,ha',hb',zero_smul,zero_smul,zero_add])
        by linarith
    have hq : 0 < c+d :=
      lt_of_not_ge fun z =>
        have hc' : c = 0 := by linarith
        have hd' : d = 0 := by linarith
        hp.ne' (flat_pair (hy.2 i) (adj_bound h₁) ha hb
          (by rw [e,hc',hd',zero_smul,zero_smul,zero_add]))
    Crossing.no_meet C04 hy hs (C03_cap hy hs hu) hu (adj_ne h₁) (adj_ne h₂) hik hil hjk hjl
      (adj_bound h₁) (adj_bound h₂) (Crossing.arc_positive _ _ ha hb hp)
      (by rw [e]; exact Crossing.arc_positive _ _ hc hd hq)

theorem three_apart (hy : admissible Y) (hs : stationary Y) (hu : energy Y ≤ 106.05040484)
    (h : Three Y i j k l) : Apart (Y i) (Y j) (Y k) (-Y l) := by
  intro a b c d ha hb hc hd hpos he
  have e : a • Y i + b • Y j + c • Y k = d • Y l := by
    simpa only [smul_neg,← sub_eq_add_neg,sub_eq_zero] using he
  exact
    let ⟨h₁,h₂,h₃,hil,hjl,hkl⟩ := h
    have hp : 0 < c ∨ 0 < d := by
      by_contra! hn
      have hc' := le_antisymm hn.1 hc
      have hd' := le_antisymm hn.2 hd
      have hf := flat_pair (hy.2 i) (adj_bound h₁) ha hb
        (by simpa [hc',hd'] using e)
      linarith
    let cap := C03_cap hy hs hu
    Crossing.cone_excluded (hy.2 i) (hy.2 j) (hy.2 k) (hy.2 l)
      (adj_bound h₁) (adj_bound h₂) (adj_bound h₃)
      (cap _ _ hil) (cap _ _ hjl) (cap _ _ hkl) ha hb hc hd hp e

theorem move_cont (Y : Config) (i : L) : Continuous (fun t => move Y t i) := by
  unfold move
  fun_prop
@[simp] theorem move_zero (Y : Config) (i : L) : move Y 0 i = Y i := by simp [move]

theorem perturbed (hy : admissible Y) (hs : stationary Y) (hu : energy Y ≤ 106.05040484) :
    Nonempty (Seed Y) := by
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → vol apex (move Y t i) (move Y t j) ≠ 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun ne => generic_pair Y ne
  exact
    have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        vol (move Y t i) (move Y t j) (move Y t k) ≠ 0 :=
      eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
        eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c =>
          generic_triple Y a b c
    have h3 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j k l, Two Y i j k l →
        Apart (move Y t i) (move Y t j) (-move Y t k) (-move Y t l) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
        eventually_all.mpr fun l => eventually_all.mpr fun h =>
          apart_open (move_cont Y i) (move_cont Y j) (move_cont Y k).neg (move_cont Y l).neg
            (by simpa using two_apart hy hs hu h)
    have h4 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j k l, Three Y i j k l →
        Apart (move Y t i) (move Y t j) (move Y t k) (-move Y t l) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
        eventually_all.mpr fun l => eventually_all.mpr fun h =>
          apart_open (move_cont Y i) (move_cont Y j) (move_cont Y k) (move_cont Y l).neg
            (by simpa using three_apart hy hs hu h)
    have h5 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j k, 0 < vol (Y i) (Y j) (Y k) →
        0 < vol (move Y t i) (move Y t j) (move Y t k) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
        eventually_all.mpr fun h =>
          (show ∀ᶠ t in 𝓝 (0:ℝ), 0 < vol (move Y t i) (move Y t j) (move Y t k) from
            (isOpen_lt continuous_const
              (show Continuous (fun t => vol (move Y t i) (move Y t j) (move Y t k))
                by unfold vol move; fun_prop)).mem_nhds (by simpa using h)).filter_mono
              nhdsWithin_le_nhds
    let ⟨t,e,f,g,h,k⟩ := (h1.and (h2.and (h3.and (h4.and h5)))).exists
    ⟨⟨move Y t,e,f,g,h,k⟩⟩

end T17.Draw
