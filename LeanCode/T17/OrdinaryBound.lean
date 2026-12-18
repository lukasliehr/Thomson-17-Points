import T17.OrdinaryFits

/-! # C08 radial lower bounds and the force error allowance -/
namespace T17.Anchors.PlainProof
noncomputable section
open T17.Inner.K CAP.UniPos T17.Anchors.Local T17.Separation

theorem widths : ∀ k : Band, endpoint k.castSucc < endpoint k.succ ∧
    -10^10 ≤ endpoint k.castSucc ∧ endpoint k.succ ≤ 7340000001 := by decide +kernel

theorem endpoints (k : Band) : left k < right k ∧ -1 ≤ left k ∧
    right k ≤ 7340000001 / 10^10 :=
  have h := widths k
  have h₀ : (endpoint k.castSucc:ℝ) < endpoint k.succ := by exact_mod_cast h.1
  have h₁ : -(10:ℝ)^10 ≤ endpoint k.castSucc := by exact_mod_cast h.2.1
  have h₂ : (endpoint k.succ:ℝ) ≤ 7340000001 := by exact_mod_cast h.2.2
  ⟨div_lt_div_of_pos_right h₀ (by norm_num), by
    unfold left
    linarith only [h₁], div_le_div_of_nonneg_right h₂ (by norm_num)⟩

variable {i j k : Band} {u v t : ℝ}

theorem upper (hu : u ∈ Set.Icc (left i) (right i)) : u < 1 :=
  (hu.2.trans (endpoints _).2.2).trans_lt (by norm_num)

theorem sign_sound {s : Sign} {p : Comp} (h : compare s i p = true)
    (hu : u ∈ Set.Icc (left i) (right i)) : 0 ≤ p.val (chord u) 0 0 :=
  let ⟨a,hz⟩ := Bool.and_eq_true_iff.mp h
  let ⟨b,hr⟩ := Bool.and_eq_true_iff.mp a
  let ⟨c,hl⟩ := Bool.and_eq_true_iff.mp b
  let ⟨ok,hd⟩ := Bool.and_eq_true_iff.mp c
  have h₁ : (start i:ℝ)^2 * 10^10 ≤ (2*10^10-2*endpoint i.succ)*2^120 := by
    exact_mod_cast of_decide_eq_true hl
  have h₂ : (2*10^10-2*(endpoint i.castSucc:ℝ))*2^120 ≤
      (lastCut (start i) s.cuts:ℝ)^2 * 10^10 := by exact_mod_cast of_decide_eq_true hr
  have hx : 0 < chord u := chord_pos (upper hu)
  have he := chord_back (upper hu)
  have hf : (endpoint i.castSucc:ℝ)/10^10 ≤ u := hu.1
  have hg : u ≤ (endpoint i.succ:ℝ)/10^10 := hu.2
  have hle : start i / (2:ℝ)^60 ≤ chord u :=
    le_of_sq_le_sq (by linarith only [h₁, hg, he]) hx.le
  have hge : chord u ≤ lastCut (start i) s.cuts / (2:ℝ)^60 :=
    le_of_sq_le_sq (by linarith only [h₂, hf, he]) (by positivity)
  have hp := (checkPoly_sound par s.coeff (start i) s.cuts ok (chord u)
    (by simpa only [par, Nat.cast_zero, sub_zero] using hle)
    (by simpa only [par, Nat.cast_zero, sub_zero] using hge)).1
  have hn : 0 < (s.den:ℝ) := Nat.cast_pos.mpr (of_decide_eq_true hd)
  have hw := zero_sound (a := coeff s - nat s.den * p) good hz (chord u) 0 0
  by
    rw [val_sub, coeff_val, val_mul, val_nat] at hw
    exact nonneg_of_mul_nonneg_right (hp.trans_eq (sub_eq_zero.mp hw)) hn

private theorem factor {u : ℝ} (hu : u < 1) : (chord u)^3 * (coul u)^3 = 1 := by
  rw [coul, ← mul_pow, show Real.sqrt (2 - 2*u) = chord u from rfl,
    mul_inv_cancel₀ (chord_pos hu).ne', one_pow]

theorem slope_err (hu : u ∈ Set.Icc (left i) (right i)) :
    |reading (slopeData i) u - (coul u)^3| ≤ 1/10^10 :=
  have ha := sign_sound (Bool.and_eq_true_iff.mp (slope_checked i)).1 hu
  have hb := sign_sound (Bool.and_eq_true_iff.mp (slope_checked i)).2 hu
  have hx := pow_pos (chord_pos (upper hu)) 3
  have hf := factor (upper hu)
  by
    simp only [gap, val_sub, val_add, val_mul, val_readP, tol, val_divide _ _ (by decide : 0 < 10^10),
      cubic, val_power, tau, val_productP, val_X0, chord_back (upper hu), val_nat,
      Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at ha hb
    exact abs_le.mpr ⟨le_of_mul_le_mul_left (by linarith only [ha,hf]) hx,
      le_of_mul_le_mul_left (by linarith only [hb,hf]) hx⟩

theorem pair_lower (n : Fin 11) (hu : u ∈ Set.Icc (left i) (right i)) :
    reading ((approx n).lower i) u ≤ pairTerm (endpointWitness n) u / 15 :=
  have h := sign_sound (lower_checked n i) hu
  have hx := pow_pos (chord_pos (upper hu)) 3
  have hf := factor (upper hu)
  by
    simp only [radial, val_sub, val_divide _ _ (by decide : 0 < 15), val_mul, val_readP,
      val_scaledPairP, cubic, val_power, tau, val_productP, val_X0, chord_back (upper hu),
      val_nat, Nat.cast_one, Nat.cast_ofNat] at h
    have e := pair_scale (endpointWitness n) ((chord u)^3) (upper hu)
    rw [hf] at e
    exact le_of_mul_le_mul_left (by simpa only [approx,mul_div_assoc,e] using sub_nonneg.mp h) hx

private theorem cheb_near (a : ℝ) (h₁ : 1 < a) (h₂ : a ≤ 1 + 1/10^9) :
    ∀ n : ℕ, |Anchors.cheb a n - 1| ≤ 4^n / 10^9
  | 0 => by norm_num [Anchors.cheb]
  | 1 => by rw [Anchors.cheb, abs_le]; constructor <;> linarith
  | n+2 =>
    have h := cheb_near a h₁ h₂ n
    have h' := cheb_near a h₁ h₂ (n+1)
    have hm := mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ 2*a)
    have hu := mul_le_mul_of_nonneg_right (by linarith : 2*a ≤ 5/2)
      (by positivity : 0 ≤ (4:ℝ)^(n+1) / 10^9)
    have hp : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
    by
      rw [Anchors.cheb, abs_le]
      have hv := abs_le.mp ((abs_mul (2*a) (Anchors.cheb a (n+1)-1)).trans_le
        (by simpa only [abs_of_nonneg (by linarith : 0 ≤ 2*a)] using hm.trans hu))
      simp only [pow_succ (4:ℝ)] at hv ⊢
      constructor <;> linarith only [hv, hp, abs_le.mp h, h₁, h₂]

private theorem small_cheb (hu : u ∈ Set.Icc (left i) (right i)) (n : Fin 12) :
    |Anchors.cheb ((1000*u+133)/867) n| ≤ 5/4 :=
  let a := (1000*u+133)/867
  have hl : -1 ≤ a := by
    unfold a
    linarith only [hu.1,(endpoints i).2.1]
  have hh : a ≤ 1 + 1/10^9 := by
    unfold a
    linarith only [hu.2,(endpoints i).2.2]
  if h : a ≤ 1 then (cheb_eq a n).symm ▸
    (CAP.Wsos.abs_tV_le (abs_le.mpr ⟨hl,h⟩) n).trans (by norm_num)
  else
    have hn := abs_le.mp (cheb_near a (not_le.mp h) hh n)
    have hb := pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) (show n.val ≤ 11 by omega)
    show |Anchors.cheb a n| ≤ 5/4 from abs_le.mpr
      ⟨by linarith only [hb, hn], by linarith only [hb, hn]⟩

private def weightSum (n : Fin 11) : ℕ :=
  ((List.finRange 12).map fun k => ((endpointWitness n).force.getD k.val 0).natAbs).sum

private theorem weight_cap : ∀ n, weightSum n * 8 ≤ 2^52 := by decide +kernel

private theorem weight_ineq (n : Fin 11) :
    ∑ k : Fin 12, |((endpointWitness n).force.getD k.val 0 : ℤ) / (2:ℝ)^52| ≤ 1/8 :=
  have h := weight_cap n
  have hm : (weightSum n : ℝ) * 8 ≤ 2^52 := by exact_mod_cast h
  have he : (weightSum n:ℝ) =
      ∑ k : Fin 12, |(((endpointWitness n).force.getD k.val 0:ℤ):ℝ)| := by
    simp only [weightSum, Nat.cast_list_sum]
    simpa [List.toFinset_finRange, List.map_map, Function.comp_def] using!
      List.sum_toFinset (fun k : Fin 12 => |(((endpointWitness n).force.getD k.val 0:ℤ):ℝ)|)
        (List.nodup_finRange 12) |>.symm
  by
    simp only [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2^52), ← Finset.sum_div, ← he]
    linarith only [hm]

theorem multiplier_cap (n : Fin 11) (hu : u ∈ Set.Icc (left i) (right i)) :
    |multiplier (endpointWitness n) u| ≤ 1/6 :=
  have hp := weight_ineq n
  calc
    _ ≤ ∑ k : Fin 12, |(((endpointWitness n).force.getD k.val 0:ℤ) : ℝ) / 2^52 *
        Anchors.cheb ((1000*u+133)/867) k.val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 12, |(((endpointWitness n).force.getD k.val 0:ℤ) : ℝ) / 2^52| * (5/4) :=
      Finset.sum_le_sum fun k _ =>
        (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (small_cheb hu k) (abs_nonneg _))
    _ ≤ 1/6 := by rw [← Finset.sum_mul]; linarith only [hp]

theorem unit_bound (hu : u ∈ Set.Icc (left i) (right i)) : |u| ≤ 1 :=
  abs_le.mpr ⟨(endpoints i).2.1.trans hu.1, (upper hu).le⟩

theorem adjusted_le (n : Fin 11)
    (hu : u ∈ Set.Icc (left i) (right i)) (hv : v ∈ Set.Icc (left j) (right j))
    (ht : t ∈ Set.Icc (left k) (right k)) :
    term (endpointWitness n) u v t ≤ adjusted (approx n) (endpointWitness n) j u v t +
      (1/6) * (1/10^10) * 2 :=
  have hm := multiplier_cap n hu
  have hd := slope_err hv
  have hs : |t-u*v| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (unit_bound ht) ((abs_mul _ _).trans_le
      (mul_le_mul (unit_bound hu) (unit_bound hv) (abs_nonneg _) zero_le_one))).trans (by norm_num))
  have h₀ := mul_le_mul hm hd (abs_nonneg _) (by norm_num)
  have h₁ := mul_le_mul h₀ hs (abs_nonneg _) (by norm_num)
  by
    rw [← abs_mul, ← abs_mul] at h₁
    unfold term adjusted approx
    linarith only [(abs_le.mp h₁).1]

theorem active_le (n : Fin 11)
    (hu : u ∈ Set.Icc (left i) (right i)) (hv : v ∈ Set.Icc (left j) (right j))
    (ht : t ∈ Set.Icc (left k) (right k)) :
    active (approx n) (endpointWitness n) i j k u v t ≤ L (endpointWitness n) u v t := by
  unfold active L
  linarith only [pair_lower n hu, pair_lower n hv, pair_lower n ht,
    adjusted_le n hu hv ht, adjusted_le n hv hu ht, adjusted_le n hu ht hv,
    adjusted_le n ht hu hv, adjusted_le n hv ht hu, adjusted_le n ht hv hu]


end
end T17.Anchors.PlainProof
