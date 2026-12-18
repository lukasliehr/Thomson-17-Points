import T17.LabelsBoxes

/-! Symmetries of the cleared C08 polynomials. The ordinary comparison
can order the three chord lengths. In either unmarked radial comparison
only one of the two noncontact orientations needs to be replayed. -/
namespace T17.Anchors.Local
open T17.Labels.Many Separation
noncomputable section

theorem poly_swap12 (w : Witness) (d x y z r s t : ℝ) :
    poly w d y x z s r t = poly w d x y z r s t := by
  unfold poly
  ring

theorem poly_swap23 (w : Witness) (d x y z r s t : ℝ) :
    poly w d x z y r t s = poly w d x y z r s t := by
  unfold poly
  ring

theorem plain_swap12 (w : Witness) (x y z : ℝ) :
    plain w y x z = plain w x y z := by
  rw [plain,plain,mul_comm y x,poly_swap12]

theorem plain_swap23 (w : Witness) (x y z : ℝ) :
    plain w x z y = plain w x y z := by
  rw [plain,plain,mul_right_comm x z y,mul_comm z y,poly_swap23]

theorem det_swap12 (r s t : ℝ) : Δ s r t = Δ r s t := by
  unfold Δ
  ring

theorem det_swap23 (r s t : ℝ) : Δ r t s = Δ r s t := by
  unfold Δ
  ring

theorem box12 {x y z : ℝ} (h : Box x y z) : Box y x z :=
  ⟨h.2.1,h.1,h.2.2.1,h.2.2.2.trans_eq (det_swap12 _ _ _).symm⟩

theorem box23 {x y z : ℝ} (h : Box x y z) : Box x z y :=
  ⟨h.1,h.2.2.1,h.2.1,h.2.2.2.trans_eq (det_swap23 _ _ _).symm⟩

theorem main_swap (w : Witness) (t r s D : ℝ) :
    mainPart w t s r D = mainPart w t r s D :=
  congrArg List.sum (List.map_congr_left fun _ _ => add_comm _ _)

theorem normal_swap (w : Witness) (t r s D : ℝ) :
    normalPart w t s r D = normalPart w t r s D :=
  congrArg List.sum (List.map_congr_left fun _ _ => add_comm _ _)

theorem P_swap (w : Witness) (d x y z t r s : ℝ) :
    P w d y x z t s r = P w d x y z t r s := by
  rw [P,P,poly_swap23,det_swap23,gain,gain,main_swap w t s r]
  ring

theorem R_swap (w : Witness) (d t r s : ℝ) :
    R w d t s r = R w d t r s := by
  rw [R,R,det_swap23,normal_swap]

theorem numerator_swap (w : Witness) (x y z : ℝ) :
    numerator w y x z = numerator w x y z := by
  rw [numerator,numerator,mul_comm y x,P_swap]

theorem odd_swap (w : Witness) (x y z : ℝ) :
    oddPart w y x z = oddPart w x y z := by
  rw [oddPart,oddPart,mul_comm y x,R_swap]

theorem numeratorOne_swap (x y z : ℝ) (h : Bool) :
    numeratorOne y x z h = numeratorOne x y z h := by
  rw [numeratorOne,numeratorOne,mul_comm y x,P₁,P₁,P_swap,sub_right_comm (1.422:ℝ) (pairT y) (pairT x)]

theorem oddOne_swap (x y z : ℝ) :
    oddPartOne y x z = oddPartOne x y z := by
  rw [oddPartOne,oddPartOne,mul_comm y x,R₁,R₁,R_swap,
    add_comm ((x*z)^3) ((y*z)^3)]

end
end T17.Anchors.Local

