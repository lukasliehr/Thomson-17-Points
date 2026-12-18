import T17.LabelsBonus

/-! Every marked C08 slack also depends only on the three Gram entries
and one signed normal component. -/
namespace T17.Anchors.Local
open T17.Inner Squares Separation Real
open scoped RealInnerProductSpace
noncomputable section

variable {w : Witness} {Y : Config} {i j k c : I} {n : V}

def opening (t r s : ℝ) :=
  (s-t*r) * coul r ^ 3 + (r-t*s) * coul s ^ 3 + (1+t) * coul t / 15

def unmarked (w : Witness) (t r s z : ℝ) :=
  L w t r s + 680 * τ w / 15 + boost w t r s z

def M₀ (w : Witness) (t r s z : ℝ) :=
  unmarked w t r s z + (w.opening:ℝ) / 2^52 * opening t r s

def M₁ (w : Witness) (t r s z : ℝ) (h : Bool) :=
  unmarked w t r s z +
    ((w.opening:ℝ) / 2^52 * opening t r s +
    (w.normal:ℝ) / 2^52 * base w * √(1-t^2) * (z * (coul r ^ 3 + coul s ^ 3)) +
    ((w.charge:ℝ) / 2^52 + 0.082*(t-1/4)) * ((if h then (1:ℝ) else 0) - 1/15) +
    ((w.mult:ℝ) / 2^52) * ((if h then 1.422-r-s else 0) + (t+1.172-1.422)/15))

theorem opening_eq (ha : admissible Y) (i j k : I) :
    openingTerm Y i j k = opening (gram Y i j) (gram Y i k) (gram Y j k) := by
  simp only [openingTerm,Separation.residual,forceProj,gram_symm Y j i,opening,inv_coul ha]

theorem unmarked_eq (ha : admissible Y) (hw : w ∈ witnesses)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ht : 0 < 1 - gram Y i j ^ 2) {ε : ℝ} (he : ε^2 = 1) (d : I → ℝ) :
    let n := oriented (Y i) (Y j) ε
    marked Y w (anchored hw Y i j n (auxFrame ha)) i j d k =
    unmarked w (gram Y i j) (gram Y i k) (gram Y j k) ⟪n,Y k⟫ + d k :=
  have he' : ∀ a, Frame Y a (auxFrame ha a) := Classical.choose_spec (aux_exists Y ha)
  by
    simp only [marked,slack_eq hw ha he' he ht,bonus_eq ha hw hij hik hjk
      (oriented_left _ _ _) (oriented_right _ _ _),unmarked]
    exact congrArg (fun q => q + 680 * τ w / 15 +
      boost w (gram Y i j) (gram Y i k) (gram Y j k) ⟪oriented (Y i) (Y j) ε,Y k⟫ + d k)
      (marked_eq ha w hij hik hjk)

theorem zero_eq (ha : admissible Y) {e : ℤ} (he : e ∈ endpoints)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ht : 0 < 1 - gram Y i j ^ 2) :
    markedZero ha he i j k =
      M₀ (data he) (gram Y i j) (gram Y i k) (gram Y j k) ⟪oriented (Y i) (Y j) 1,Y k⟫ :=
  (unmarked_eq ha (data_spec he).1 hij hik hjk ht (one_pow _) _).trans (by
    rw [usual,baseCorrection,opening_eq ha,M₀])

theorem one_eq (ha : admissible Y) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ht : 0 < 1 - gram Y i j ^ 2) (c : I) :
    let n := oriented (Y i) (Y j) (chooseSign (Y i) (Y j) (Y c))
    markedOne ha i j c k =
      M₁ (data oneAt) (gram Y i j) (gram Y i k) (gram Y j k) ⟪n,Y k⟫ (decide (k = c)) :=
  (unmarked_eq ha (data_spec oneAt).1 hij hik hjk ht (sign_sq _ _ _) _).trans (by
    simp only [extra,oneCorrection,baseCorrection,opening_eq ha,normalTerm,M₁,inv_coul ha,
      decide_eq_true_eq]
    by_cases e : k = c <;> simp only [e,if_false])

end
end T17.Anchors.Local

