import T17.LabelsFeatures
import T17.LabelsTriple

/-! The signed determinant supplies a common anchor normal. The sign can be
chosen to put the unique common contact on the positive side. -/
namespace T17.Anchors
open T17.Labels.Many T17.Inner Real
open scoped RealInnerProductSpace
noncomputable section

def cross (x y : V) : V :=
  !₂[x 1*y 2-x 2*y 1, x 2*y 0-x 0*y 2, x 0*y 1-x 1*y 0]

def oriented (x y : V) (ε : ℝ) : V :=
  (ε / √(1 - ⟪x,y⟫^2)) • cross x y

theorem cross_inner (x y z : V) : ⟪cross x y,z⟫ = volume x y z := by
  simp [inner_xyz,cross,volume]

theorem oriented_inner (x y z : V) (ε : ℝ) :
    ⟪oriented x y ε,z⟫ = ε / √(1 - ⟪x,y⟫^2) * volume x y z := by
  rw [oriented,real_inner_smul_left,cross_inner]

theorem oriented_left (x y : V) (ε : ℝ) : ⟪oriented x y ε,x⟫ = 0 := by
  rw [oriented_inner, volume]
  ring

theorem oriented_right (x y : V) (ε : ℝ) : ⟪oriented x y ε,y⟫ = 0 := by
  rw [oriented_inner, volume]
  ring

theorem gram_det_nonneg {x y z : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ Δ ⟪x,y⟫ ⟪x,z⟫ ⟪y,z⟫ :=
  (sq_nonneg _).trans_eq (volume_square hx hy hz)

def chooseSign (x y c : V) : ℝ := if volume x y c < 0 then -1 else 1

theorem sign_sq (x y c : V) : chooseSign x y c ^ 2 = 1 :=
  if h : volume x y c < 0 then by norm_num [chooseSign,h]
  else by norm_num [chooseSign,h]

theorem normal_positive (x y c : V) : 0 ≤ ⟪oriented x y (chooseSign x y c), c⟫ :=
  have h : 0 ≤ chooseSign x y c * volume x y c :=
    if hn : volume x y c < 0 then by simpa [chooseSign,hn] using hn.le
    else by simpa [chooseSign,hn] using le_of_not_gt hn
  by simpa only [oriented_inner,div_mul_eq_mul_div] using!
    div_nonneg h (sqrt_nonneg (1 - ⟪x,y⟫^2))

theorem projected_square {x y z : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    {ε : ℝ} (hε : ε^2 = 1) (ht : 0 < 1-⟪x,y⟫^2) :
    (√(1-⟪x,y⟫^2)*⟪oriented x y ε,z⟫)^2 = Δ ⟪x,y⟫ ⟪x,z⟫ ⟪y,z⟫ :=
  have hn := (sqrt_pos.mpr ht).ne'
  by rw [oriented_inner,← mul_assoc,mul_div_cancel₀ ε hn,mul_pow,hε,one_mul,volume_square hx hy hz]

theorem frame_product {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {ε : ℝ} (hε : ε^2 = 1) (ht : 0 < 1-⟪x,y⟫^2) (z v : V) :
    ((⟪y,z⟫ - ⟪x,y⟫ * ⟪x,z⟫) / √(1 - ⟪x,y⟫^2)) *
      ((⟪y,v⟫ - ⟪x,y⟫ * ⟪x,v⟫) / √(1 - ⟪x,y⟫^2)) +
      ⟪oriented x y ε,z⟫ * ⟪oriented x y ε,v⟫ = ⟪z,v⟫ - ⟪x,z⟫ * ⟪x,v⟫ := by
  rw [oriented_inner,oriented_inner,mul_mul_mul_comm (ε/_) (volume _ _ _),
    ← sq,div_pow,hε,sq_sqrt ht.le,div_mul_div_comm,← sq,sq_sqrt ht.le,volume_unit hx hy]
  field_simp [ht.ne']
  ring

theorem anchored_imag {Y : Config} (ha : admissible Y) {i j : I}
    {ε : ℝ} (hε : ε^2 = 1) (ht : 0 < 1 - gram Y i j ^ 2) (k : I) :
    let n := oriented (Y i) (Y j) ε
    let v := direction Y i j n k
    √(1-gram Y i j ^ 2) * v.im = √(Δ (gram Y i j) (gram Y i k) (gram Y j k)) ∨
      √(1-gram Y i j ^ 2) * v.im = -√(Δ (gram Y i j) (gram Y i k) (gram Y j k)) :=
  sq_eq_sq_iff_eq_or_eq_neg.mp
    ((projected_square (ha.2 i) (ha.2 j) (ha.2 k) hε ht).trans
      (sq_sqrt (gram_det_nonneg (ha.2 i) (ha.2 j) (ha.2 k))).symm)

end
end T17.Anchors

