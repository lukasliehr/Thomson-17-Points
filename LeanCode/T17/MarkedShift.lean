import T17.MarkedLower

/-! Direct use of the affine chart substitutions, before homogenization.
The signed coordinates are all expressed with denominator 10^10. -/
noncomputable section
namespace T17.Anchors.MarkCode
open CAP.Bernstein T17.Anchors.PlainProof Rank.Fraction
set_option exponentiation.threshold 8192

def wideBox (i : Case) (j k : Band) (n V aH : ℕ) : Params :=
  let r := xlow i j
  let s := ylow i k
  let t := lowT i * 10^7
  ⟨n,V,aH,0,1,
    r.toNat,(xhigh i j-r).toNat,(-r).toNat,10^10,
    s.toNat,(yhigh k-s).toNat,(-s).toNat,10^10,
    t.toNat,(highT i*10^7-t).toNat,(-t).toNat,10^10⟩

def shifted (i : Case) (j k : Band) (V aH scale data : ℕ) (c : Certificate) : Bool :=
  let p := wideBox i j k c.degree V aH
  let ratio := scale * (10^10)^(3*c.degree)
  (decide (xlow i j ≤ xhigh i j ∧ ylow i k ≤ yhigh k) &&
    passes c.box 512 c.y (guard i j k)) &&
  Shift.numCheck ratio p c.box data c.x

private theorem interp (l h : ℤ) (hle : l ≤ h) (x : ℝ) :
    ((l.toNat:ℝ) + (h-l).toNat*x - (-l).toNat)/10^10 =
      (l:ℝ)/10^10 + ((h:ℝ)/10^10-l/10^10)*x :=
  have ha : (l.toNat:ℝ) - (-l).toNat = (l:ℝ) := by
    simpa only [Int.cast_sub,Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ)
      (Int.toNat_sub_toNat_neg l)
  have hb : ((h-l).toNat:ℝ) = (h:ℝ)-l := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hle)
  by
    rw [hb]
    linear_combination ha / (10:ℝ)^10

private theorem chartT (i : Case) (x y z : ℝ) :
    (((lowT i*10^7).toNat:ℝ) + (highT i*10^7-lowT i*10^7).toNat*z -
      (-(lowT i*10^7)).toNat)/10^10 = val x y z (axT i) :=
  have h := (charts i).2.2.1
  by
    rw [interp _ _ (mul_le_mul_of_nonneg_right h (by norm_num)),axT,
      axis_val (by decide : 0 < 1000)]
    simp [Int.cast_mul]
    ring

theorem shifted_sound {i : Case} {j k : Band} {V aH scale data : ℕ} {c : Certificate}
    (h : shifted i j k V aH scale data c = true)
    (hs : Labels.Floor.Safe c.box c.x c.y) (x y z : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ Labels.Many.Δ (val x y z (axT i)) (val x y z (axR i j)) (val x y z (axS i k))) :
    0 ≤ pEval (wideBox i j k c.degree V aH) data
      (val x y z (axR i j)) (val x y z (axS i k)) (val x y z (axT i)) :=
  let p := wideBox i j k c.degree V aH
  let ratio := scale * (10^10)^(3*c.degree)
  let ⟨h₁,hcheck⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hbox,hg⟩ := Bool.and_eq_true_iff.mp h₁
  let ⟨hL,hU⟩ := of_decide_eq_true hbox
  have hY := lower_bound (f := guard i j k) hg hx.1 hy.1 hz.1
  have ht := hY.trans ((congrArg ((2:ℝ)^74 * ·) (guard_val i j k x y z)).le.trans
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr hd)))
  have he : Shift.numCheck ratio p c.box data c.x = true := hcheck
  let ⟨hp,_,_,_,hd',_,hl,_⟩ := Shift.unpack_check he
  have hbound := (Nat.le_add_right _ _).trans_lt hl
  let ⟨_,_,hf,hg',hu⟩ := desc_stage3 p data hp rfl rfl rfl hd' hbound
  have hw := (Shift.compare_real he hf hg' hx.1 hy.1 hz.1).trans_eq (hu x y z)
  have hv := nonneg_of_mul_nonneg_right
    ((mul_nonneg (Nat.cast_nonneg _) (hs _ _ _ hx hy hz ht)).trans hw)
    (show 0 < ((10:ℝ)^10)^(3*p.n) by positivity)
  by
    simp only [p,wideBox,interp _ _ hL,interp _ _ hU,chartT i x y z] at hv
    simpa only [axR,axS,axis_val (by decide : 0 < 10^10),Nat.cast_pow,Nat.cast_ofNat] using! hv

end T17.Anchors.MarkCode
#print axioms T17.Anchors.MarkCode.shifted_sound
