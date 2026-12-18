import T17.LabelsGap
import T17.SeparationProjection

/-! C03. Odd angular multipliers vanish. Reflection allows the same
noncontact branch to be used in both orientations of the two anchors. -/
namespace T17.Labels.Gap
open T17.Separation
noncomputable section

def Symmetric (w : AnchorWitness) := ∀ t r s, w.lin t r s = w.lin t s r

theorem swapped (w : AnchorWitness) (h : Symmetric w) (l f x y t : ℝ) :
    price w l f x y t = price w l f y x t := by
  simp only [price,h t (pairT x) (pairT y)]
  ring

theorem side_swap (x y t : ℝ) : checkSide x y t = checkSide y x t := by
  unfold checkSide
  ring

def Left (w z : AnchorWitness) (l h f : ℝ) : Prop :=
  ∀ x ∈ Set.Icc xFree 2, ∀ y ∈ Set.Icc xMin 2, ∀ t ∈ Set.Icc l h,
    checkSide x y t ≤ 0 → 0 ≤ (h-t)*price w l f x y t + (t-l)*price z l f x y t

theorem both_orientations {w z : AnchorWitness} (hw : Symmetric w) (hz : Symmetric z)
    {l h f : ℝ} (hp : Left w z l h f) : PriceTest w z l h f :=
  fun x hx y hy t ht hf hs =>
    hf.elim (fun he => hp x ⟨he,hx.2⟩ y hy t ht hs) fun he =>
      by rw [swapped w hw l f x y t, swapped z hz l f x y t]
         exact hp y ⟨he,hy.2⟩ x hx t ht ((side_swap y x t).le.trans hs)

theorem radial_flip (u v : ℝ) (m : ℕ) :
    radial u (-v) m = (-1:ℝ)^m * radial u v m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [radial]
  | one => simp [radial]
  | more k h₀ h₁ =>
    rw [radial, radial, h₀, h₁, pow_succ, pow_succ]
    ring

theorem induced_symmetric {P : Support}
    (hp : ∀ t u v, P.linear t u (-v) = P.linear t u v) (c h h' : ℝ) :
    Symmetric (induced P c h h') :=
  fun t r s => by
    simp only [induced,add_comm s r, ← neg_sub r s, neg_div, hp]

theorem rad0 (u v : ℝ) : radial u (-v) 0 = radial u v 0 := by
  simpa only [show (-1:ℝ)^0 = 1 by norm_num,one_mul] using radial_flip u v 0

theorem rad2 (u v : ℝ) : radial u (-v) 2 = radial u v 2 := by
  simpa only [show (-1:ℝ)^2 = 1 by norm_num,one_mul] using radial_flip u v 2

theorem rad4 (u v : ℝ) : radial u (-v) 4 = radial u v 4 := by
  simpa only [show (-1:ℝ)^4 = 1 by norm_num,one_mul] using radial_flip u v 4

theorem rad6 (u v : ℝ) : radial u (-v) 6 = radial u v 6 := by
  simpa only [show (-1:ℝ)^6 = 1 by norm_num,one_mul] using radial_flip u v 6

theorem rad8 (u v : ℝ) : radial u (-v) 8 = radial u v 8 := by
  simpa only [show (-1:ℝ)^8 = 1 by norm_num,one_mul] using radial_flip u v 8

theorem rad10 (u v : ℝ) : radial u (-v) 10 = radial u v 10 := by
  simpa only [show (-1:ℝ)^10 = 1 by norm_num,one_mul] using radial_flip u v 10

theorem mirror00 : Symmetric Gap00.witness :=
  induced_symmetric (P := Gap00.support) (fun t u v => by
    simp only [Gap00.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap00.weight, Gap00.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

end
end T17.Labels.Gap

