import T17.ExteriorBoxes

/-! C14. The 14 center values in the exterior boxes in Showcase order. -/
namespace T17.Exterior
open CAP.Interval Radical
noncomputable section

def signedCenter (i j : Fin 17) : ℤ := if i = j then 10^9 else (box (orbit i j)).cen

def centerBall (z : ℤ) : Ball :=
  fsub B (ratB p B z.toNat (10^9)) (ratB p B (-z).toNat (10^9))

def errorBall : Ball := ratB p B 1 (10^9)

def centerOK (i j : Fin 17) : Bool :=
  let e := fsub B (centerBall (signedCenter i j)) (refBall (referenceIndex i) (referenceIndex j))
  posB B (fadd B errorBall e) && posB B (fsub B errorBall e)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem centers_checked : Labels.allPairs centerOK = true := by decide +kernel

theorem signed_mem (z : ℤ) : Contains (centerBall z) ((z:ℝ) / ((10^9:ℕ):ℝ)) :=
  have h : (z:ℝ) / ((10^9:ℕ):ℝ) =
      (z.toNat:ℝ) / ((10^9:ℕ):ℝ) - ((-z).toNat:ℝ) / ((10^9:ℕ):ℝ) := by
    simpa only [Int.cast_sub, Int.cast_natCast, sub_div] using
      congrArg (fun t : ℤ => (t:ℝ) / ((10^9:ℕ):ℝ)) (Int.toNat_sub_toNat_neg z).symm
  h.symm ▸ fsub_sound (ratB_sound p B z.toNat (10^9)) (ratB_sound p B (-z).toNat (10^9))

theorem center_mem (i j : Fin 17) : Contains (centerBall (signedCenter i j)) (centers i j) :=
  have h : centers i j = (signedCenter i j : ℝ) / ((10^9:ℕ):ℝ) :=
    if he : i = j then by norm_num [he, centers, signedCenter]
    else by norm_num [he, centers, signedCenter, Box.center]
  h.symm ▸ signed_mem _

theorem error_mem : Contains errorBall (1 / 10^9) := by
  convert! ratB_sound p B 1 (10^9) using 1
  norm_num

theorem centers_near : nearTable centers referenceTable (1 / 10^9) :=
  fun i j =>
    have h := Bool.and_eq_true_iff.mp (Labels.allPairs_sound centers_checked i j)
    have he := fsub_sound (center_mem i j) (ref_mem (referenceIndex i) (referenceIndex j))
    (abs_lt.mpr
      ⟨neg_lt_iff_pos_add.mpr ((posB_sound (fadd_sound error_mem he) h.1).trans_eq (add_comm _ _)),
       sub_pos.mp (posB_sound (fsub_sound error_mem he) h.2)⟩).le

end
end T17.Exterior

