import T17.MarkedShift

/-! Exact affine substitution before products or squaring. Keeping the
three transforms at the original polynomial degree avoids a large
intermediate table when comparing the signed normal component. -/
noncomputable section
namespace T17.Anchors.MarkCode
open CAP CAP.Bernstein T17.Anchors.PlainProof Rank.Fraction
set_option exponentiation.threshold 8192

def target (P : Params) (H : ℕ) : Params := {P with aH := H}

def rawBias (P : Params) (H : ℕ) : ℕ :=
  Nat.mul (Nat.shiftLeft 1 (Nat.sub H 1)) (ones P.V (cube P.n))

def transformed (P : Params) (H data : ℕ) : ℕ :=
  let a := root P data
  Nat.sub (Nat.add a.1 (rawBias P H)) a.2

def exactOK (P : Params) (H data : ℕ) : Bool :=
  let u := transformed P H data
  let a := root P data
  Nat.ble 1 P.V && dataOk P data && dataOk (target P H) u &&
  Nat.blt (Nat.add (rootBound P) (Nat.shiftLeft 1 H)) (Nat.shiftLeft 1 (Nat.sub P.V 1)) &&
  Nat.beq (Nat.add a.1 (rawBias P H)) (Nat.add a.2 u)

def rawOK (i : Case) (j k : Band) (n V aH H data : ℕ) : Bool :=
  decide (xlow i j ≤ xhigh i j ∧ ylow i k ≤ yhigh k) &&
    exactOK (wideBox i j k n V aH) H data

variable {P : Params} {H data : ℕ} {i : Case} {j k : Band} {n V aH : ℕ}

theorem exact_parts (h : exactOK P H data = true) :
    1 ≤ P.V ∧ dataOk P data = true ∧ dataOk (target P H) (transformed P H data) = true ∧
    rootBound P + 2^H < 2^(P.V-1) ∧
    (root P data).1 + rawBias P H = (root P data).2 + transformed P H data := by
  simp only [exactOK,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,and_assoc] at h
  exact ⟨h.1,h.2.1,h.2.2.1, by
    simpa only [show ∀ n, Nat.shiftLeft 1 n = 2^n from Nat.one_shiftLeft] using! h.2.2.2.1,
    Nat.eq_of_beq_eq_true h.2.2.2.2⟩

theorem raw_data (h : rawOK i j k n V aH H data = true) :
    dataOk (target (wideBox i j k n V aH) H)
      (transformed (wideBox i j k n V aH) H data) = true :=
  (exact_parts (Bool.and_eq_true_iff.mp h).2).2.2.1

theorem exact_slots (h : exactOK P H data = true)
    {f g : ℕ → ℕ} (hf : Rep P.V P.n (root P data).1 f (rootBound P))
    (hg : Rep P.V P.n (root P data).2 g (rootBound P)) :
    ∀ e < (P.n+1)*(P.n+1)*(P.n+1),
      f e + 2^(H-1) = g e + slot P.V (transformed P H data) e :=
  let ⟨hp,_,hx,hB,hw⟩ := exact_parts h
  have hr := data_rep (target P H) (transformed P H data) hp hx
  have hb : rawBias P H = packSum P.V ((P.n+1)*(P.n+1)*(P.n+1)) (fun _ => 2^(H-1)) :=
    hr.2.1
  packSum_injective P.V ((P.n+1)*(P.n+1)*(P.n+1))
    (fun e => f e + 2^(H-1)) (fun e => g e + slot P.V (transformed P H data) e)
    (fun e he => ((Nat.add_le_add (hf.2 e he) (hr.2.2 e he)).trans_lt hB).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
    (fun e he => ((Nat.add_le_add (hg.2 e he) (hr.1.2 e he)).trans_lt hB).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
    (by
      have rep : transformed P H data = packSum P.V ((P.n+1)*(P.n+1)*(P.n+1))
          (slot P.V (transformed P H data)) := hr.1.1
      rw [hb,hf.1,hg.1,rep] at hw
      simpa only [packSum_add] using! hw)

theorem raw_eval (h : exactOK P H data = true)
    {f g : ℕ → ℕ} (hf : Rep P.V P.n (root P data).1 f (rootBound P))
    (hg : Rep P.V P.n (root P data).2 g (rootBound P)) (x y z : ℝ) :
    pEval (target P H) (transformed P H data) x y z =
      Phi (P.n+1) (hwω P.n (fun _ => 1) (xyz x y z)) f -
      Phi (P.n+1) (hwω P.n (fun _ => 1) (xyz x y z)) g :=
  let w := hwω P.n (fun _ => 1) (xyz x y z)
  have hΦ := Phi_congr (P.n+1) w
    (f := fun e => f e + 2^(H-1))
    (g := fun e => g e + slot P.V (transformed P H data) e) (exact_slots h hf hg)
  have he : Phi (P.n+1) w (slot P.V (transformed P H data)) -
      Phi (P.n+1) w (fun _ => 2^(H-1)) = pEval (target P H) (transformed P H data) x y z := by
    change Phi ((target P H).n+1) w (slot (target P H).V (transformed P H data)) -
      Phi ((target P H).n+1) w (fun _ => 2^((target P H).aH-1)) = _
    simpa only [pEval,hw,one_pow,one_mul,xyz,ite_true,ite_false, show ¬(1:ℕ) = 0 by decide,
      show ¬(2:ℕ) = 0 by decide,show ¬(2:ℕ) = 1 by decide,mul_assoc] using!
      Phi_data (target P H) (transformed P H data) (fun _ => 1) (xyz x y z)
  by
    simp only [Phi_add] at hΦ
    exact show pEval (target P H) (transformed P H data) x y z =
      Phi (P.n+1) w f - Phi (P.n+1) w g by linarith only [he,hΦ]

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


theorem raw_values (h : rawOK i j k n V aH H data = true) (x y z : ℝ) :
    pEval (target (wideBox i j k n V aH) H) (transformed (wideBox i j k n V aH) H data) x y z =
      (10^10:ℝ)^(3*n) * pEval (wideBox i j k n V aH) data
        (val x y z (axR i j)) (val x y z (axS i k)) (val x y z (axT i)) :=
  let p := wideBox i j k n V aH
  let ⟨hbox,hc⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hL,hU⟩ := of_decide_eq_true hbox
  have he : exactOK p H data = true := hc
  let ⟨hp,hd,_,hl,_⟩ := exact_parts he
  have hbound := (Nat.le_add_right _ _).trans_lt hl
  let ⟨_,_,hf,hg,hu⟩ := desc_stage3 p data hp rfl rfl rfl hd hbound
  have hv := (raw_eval he hf hg x y z).trans (hu x y z)
  by
    simp only [p,wideBox,interp _ _ hL,interp _ _ hU,chartT i x y z] at hv
    simpa only [axR,axS,axis_val (by decide : 0 < 10^10),Nat.cast_pow,Nat.cast_ofNat] using! hv

end T17.Anchors.MarkCode
#print axioms T17.Anchors.MarkCode.raw_values
