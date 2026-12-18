import T17.LabelsSquares

/-! Derive the C08 ordinary and marked energy ledger from the witness
data, the completed root inequalities and stationarity. -/
namespace T17.Anchors
open Matrix Finset Separation T17.Inner CAP.ThreePoint
open scoped RealInnerProductSpace
noncomputable section

def τ (w : Witness) : ℝ := (w.tau:ℝ)/2^52

def weights (w : Witness) : Rank.Zonal.Weights := fun k => Real.sqrt (weight w k.val)

theorem weights_sq (w : Witness) (k : Fin 18) :
    (weights w k)^2 = weight w k.val :=
  Real.sq_sqrt (weight_nonneg w k.val)

def combined (Y : Config) (A : Squares) (F : Products) : Triple :=
  A.terms + Rank.mixedForce Y F

def radial (Y : Config) (w : Witness) (T : Triple) (i j : I) : ℝ :=
  ‖Y i - Y j‖⁻¹ - rootPair T i j - 2 * Rank.Zonal.total (weights w) (gram Y i j)

def debit (w : Witness) (T : Triple) : ℝ :=
  bound w + τ w + (rootConst T + 17 * Rank.Zonal.mass (weights w)) / 680

def ordinary (Y : Config) (w : Witness) (T : Triple) (i j k : I) : ℝ :=
  shares (fun u v _ => radial Y w T u v / 15) i j k - rootMixed T i j k - debit w T

theorem radial_account (Y : Config) (w : Witness) (T : Triple) {i j : I} (hij : i < j) :
    shareSum (fun u v _ => radial Y w T u v / 15) i j +
      rootPair T i j + 2 * Rank.Zonal.total (weights w) (gram Y i j) ≤ ‖Y i-Y j‖⁻¹ + 0 + 0 := by
  rw [Rank.share_const _ hij.ne,radial]
  linarith

theorem triple_account (Y : Config) (w : Witness) (T : Triple) (i j k : I) :
    ordinary Y w T i j k + debit w T + rootMixed T i j k ≤
      shares (fun u v _ => radial Y w T u v / 15) i j k + 0 := by
  simp only [ordinary,sub_add_cancel,add_zero,le_refl]

theorem ledger {Y : Config} (ha : admissible Y) (w : Witness) (T : Triple) :
    680 * (bound w + τ w) + triples (ordinary Y w T) + sum3 T ≤ energy Y :=
  have h0 : 0 ≤ rootConst T - sum3 T + pairs (rootPair T) + triples (rootMixed T) := by
    linarith only [root_identity T]
  have h := Inner.account (Y := Y) (fun i j _ => radial Y w T i j / 15)
    (rootMixed T) (fun i j k => ordinary Y w T i j k + debit w T) (fun _ _ _ => 0)
    (rootPair T) (fun i j => 2 * Rank.Zonal.total (weights w) (gram Y i j))
    (fun _ _ => 0) (fun _ _ => 0) (rootConst T - sum3 T) (17 * Rank.Zonal.mass (weights w))
    h0 (Rank.Zonal.charge (weights w) ha) (fun _ _ hij => radial_account Y w T hij)
    (fun i j k _ _ => triple_account Y w T i j k)
  by
    rw [triples_add, Rank.triple_const, debit,
      show pairs (fun _ _ => 0) = 0 by simp [pairs],Rank.triple_const] at h
    linarith only [h]

theorem mixed_sum {Y : Config} (hs : stationary Y) (A : Squares) (F : Products) :
    sum3 (combined Y A F) = sum3 A.terms :=
  have h : sum3 (combined Y A F) = sum3 A.terms + sum3 (Rank.mixedForce Y F) := by
    simp only [combined, sum3, Pi.add_apply,sum_add_distrib]
  h.trans (by rw [Rank.force_zero hs, add_zero])

end
end T17.Anchors

