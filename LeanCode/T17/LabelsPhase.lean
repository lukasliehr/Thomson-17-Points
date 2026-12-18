import T17.LabelsCoordinates

/-! The root phases give exactly the required angular kernel.
Changing from the first to the second anchor preserves the chosen normal. -/
namespace T17.Anchors
open T17.Labels.Many T17.Inner CAP.ThreePoint Real
open scoped RealInnerProductSpace
noncomputable section

def Frame (Y : Config) (i : I) (p : I → ℂ) : Prop :=
  ∀ j k, (p j).re * (p k).re + (p j).im * (p k).im =
    gram Y j k - gram Y i j * gram Y i k

variable {Y : Config} {i j : I}

theorem frame_of_direction (ha : admissible Y) {ε : ℝ} (hε : ε^2 = 1)
    (ht : 0 < 1 - gram Y i j ^ 2) :
    Frame Y i (direction Y i j (oriented (Y i) (Y j) ε)) :=
  fun k l => frame_product (ha.2 i) (ha.2 j) hε ht (Y k) (Y l)

theorem volume_reverse (x y z : V) : volume y x z = -volume x y z := by
  unfold volume
  ring

theorem oriented_flip (x y : V) (ε : ℝ) :
    oriented y x (-ε) = oriented x y ε :=
  ext_inner_right ℝ fun z => by
    rw [oriented_inner,oriented_inner,volume_reverse,real_inner_comm y x]
    ring

theorem frame_other (ha : admissible Y) {ε : ℝ} (hε : ε^2 = 1)
    (ht : 0 < 1 - gram Y i j ^ 2) :
    Frame Y j (direction Y j i (oriented (Y i) (Y j) ε)) :=
  have ht' : 0 < 1 - gram Y j i ^ 2 := by
    rw [Separation.gram_symm Y j i]
    exact ht
  have hε' : (-ε)^2 = 1 := (neg_sq _).trans hε
  by simpa only [oriented_flip] using frame_of_direction ha hε' ht'

theorem aux_exists (Y : Config) (ha : admissible Y) :
    ∃ aux : I → I → ℂ, ∀ i, Frame Y i (aux i) :=
  have ex : ∀ i, ∃ p : I → ℂ, Frame Y i p :=
    fun i =>
      let ⟨p,q,h⟩ := frame_coords (Y i) (ha.2 i)
      ⟨fun j => ⟨p (Y j), q (Y j)⟩, fun j k =>
        show p (Y j)*p (Y k)+q (Y j)*q (Y k) = ⟪Y j,Y k⟫ - ⟪Y i,Y j⟫*⟪Y i,Y k⟫ from
          by linarith only [h (Y j) (Y k)]⟩
  Classical.axiomOfChoice ex

theorem all_frames (ha : admissible Y) {ε : ℝ} (hε : ε^2 = 1)
    (ht : 0 < 1 - gram Y i j ^ 2) {aux : I → I → ℂ} (he : ∀ k, Frame Y k (aux k)) (k : I) :
    Frame Y k (phases Y i j (oriented (Y i) (Y j) ε) aux k) :=
  if h : k=i then by simpa [Frame,h,phases] using frame_of_direction ha hε ht
  else if h' : k=j then by
    simpa [Frame,phases,h',show j ≠ i from h' ▸ h] using frame_other ha hε ht
  else by simpa only [Frame,phases,if_neg h,if_neg h'] using he k

theorem Frame.norm {p : I → ℂ} (hf : Frame Y i p) (ha : admissible Y) (k : I) :
    Complex.normSq (p k) = 1 - gram Y i k ^ 2 := by
  simpa only [Complex.normSq_apply, Separation.gram_one ha, sq] using hf k k

theorem Frame.harmonic {p : I → ℂ} (hf : Frame Y i p) (ha : admissible Y) (k l : I)
    (m : ℕ) : Inner.Q m (gram Y i k) (gram Y i l) (gram Y k l) =
      (p k ^ m).re * (p l ^ m).re + (p k ^ m).im * (p l ^ m).im :=
  have hr : (p k * (starRingEnd ℂ) (p l)).re =
      gram Y k l - gram Y i k * gram Y i l := by
    simpa only [Complex.mul_re, Complex.conj_re, Complex.conj_im,mul_neg,sub_neg_eq_add]
      using hf k l
  have hn : Complex.normSq (p k * (starRingEnd ℂ) (p l)) =
      (1 - gram Y i k ^ 2) * (1 - gram Y i l ^ 2) := by
    rw [map_mul, Complex.normSq_conj, hf.norm ha, hf.norm ha]
  by rw [Inner.Q, (evR_QZ _ _ _ _ hr hn m).1, mul_pow, ← map_pow,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]

end
end T17.Anchors

