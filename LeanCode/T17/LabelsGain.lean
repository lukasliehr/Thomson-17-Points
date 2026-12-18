import T17.LabelsWave

namespace T17.Anchors.Local
open T17.Inner Squares Real
noncomputable section

variable {w : Witness} {t r s z D : ℝ}

def projRe (w : Witness) (b : Block) (t r s D : ℝ) :=
  (wave (s-t*r) D (mode w b)).1 * J b (basisAt w b r) (marker w b 0)

def projIm (w : Witness) (b : Block) (t r s D : ℝ) :=
  (wave (s-t*r) D (mode w b)).2 * J b (basisAt w b r) (marker w b 1)

def diagPart (w : Witness) (b : Block) (t : ℝ) :=
  (1-t^2)^mode w b * pairing b (marker w b 0) (marker w b 0) +
  (1-t^2)^mode w b * pairing b (marker w b 1) (marker w b 1)

theorem diag_eq (w : Witness) (b : Block) (ht : 0 < 1-t^2) :
    trailing w b t = diagPart w b t := by
  rw [trailing,tail_eq,tail_eq,pairing_smul,pairing_smul,←sq,
    pow_right_comm _ (mode w b) 2,sq_sqrt ht.le,diagPart]

theorem summed (f g : Block → ℝ) (u : ℝ) :
    ∀ l : List Block, (l.map fun b => f b + u * g b).sum =
      (l.map f).sum + u * (l.map g).sum
  | [] => by simp
  | b :: l => by
    rw [List.map_cons,List.sum_cons,summed f g u l,List.map_cons,List.sum_cons,
      List.map_cons,List.sum_cons]
    ring

def mainPart (w : Witness) (t r s D : ℝ) :=
  (w.blocks.map (fun b => projRe w b t r s D + projRe w b t s r D)).sum

def normalPart (w : Witness) (t r s D : ℝ) :=
  (w.blocks.map (fun b => projIm w b t r s D + projIm w b t s r D)).sum

def polar (w : Witness) (t : ℝ) := (w.blocks.map fun b => projRe w b t t 1 0).sum

def decay (w : Witness) (t : ℝ) :=
  (w.blocks.map fun b => diagPart w b t + diagPart w b t).sum

def gain (w : Witness) (t r s D : ℝ) :=
  mainPart w t r s D + (polar w t + polar w t - decay w t) / 15

theorem polar_eq (w : Witness) (ht : 0 < 1-t^2) : along w t = polar w t :=
  congrArg List.sum (List.map_congr_left fun b _ => by
    simpa only [projRe,mul_zero,zero_mul,add_zero] using
      split_signal w b (r := t) (s := 1) (z := 0) ht (D := 0) (by norm_num))

theorem trace_eq (w : Witness) (ht : 0 < 1-t^2) : trace w t = decay w t :=
  congrArg List.sum (List.map_congr_left fun b _ =>
    congrArg₂ (· + ·) (diag_eq w b ht) (diag_eq w b ht))

theorem joint_eq (w : Witness) (r s : ℝ) (ht : 0 < 1-t^2)
    (hd : (√(1-t^2)*z)^2 = D) :
    joint w t r s z = mainPart w t r s D + (√(1-t^2)*z) * normalPart w t r s D :=
  have eq (b : Block) : signal w b t r s z + signal w b t s r z =
      (projRe w b t r s D + projRe w b t s r D) +
        (√(1-t^2)*z) * (projIm w b t r s D + projIm w b t s r D) := by
    rw [split_signal w b ht hd,split_signal w b ht hd,projRe,projRe,projIm,projIm]
    ring
  (congrArg List.sum (List.map_congr_left (l := w.blocks) (fun b _ => eq b))).trans
    (summed _ _ _ _)

theorem boost_eq (w : Witness) (r s : ℝ) (ht : 0 < 1-t^2)
    (hd : (√(1-t^2)*z)^2 = D) :
    boost w t r s z = gain w t r s D + (√(1-t^2)*z) * normalPart w t r s D := by
  rw [boost,joint_eq w r s ht hd,polar_eq w ht,trace_eq w ht,gain]
  ring

end
end T17.Anchors.Local

