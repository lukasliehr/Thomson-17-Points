import T17.LabelsParity
import T17.LabelsOrdered

/-! One radial orientation per no-common interval suffices for the
entire C03 gap and for the marked tests of C08. -/
namespace T17.Labels.Gap
open T17.Separation
noncomputable section

theorem mirror01 : Symmetric Gap01.witness :=
  induced_symmetric (P := Gap01.support) (fun t u v => by
    simp only [Gap01.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap01.weight, Gap01.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

theorem mirror02 : Symmetric Gap02.witness :=
  induced_symmetric (P := Gap02.support) (fun t u v => by
    simp only [Gap02.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap02.weight, Gap02.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

theorem mirror03 : Symmetric Gap03.witness :=
  induced_symmetric (P := Gap03.support) (fun t u v => by
    simp only [Gap03.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap03.weight, Gap03.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

theorem mirror04 : Symmetric Gap04.witness :=
  induced_symmetric (P := Gap04.support) (fun t u v => by
    simp only [Gap04.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap04.weight, Gap04.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

theorem mirror05 : Symmetric Gap05.witness :=
  induced_symmetric (P := Gap05.support) (fun t u v => by
    simp only [Gap05.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap05.weight, Gap05.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

theorem mirror06 : Symmetric Gap06.witness :=
  induced_symmetric (P := Gap06.support) (fun t u v => by
    simp only [Gap06.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap06.weight, Gap06.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

theorem mirror07 : Symmetric Gap07.witness :=
  induced_symmetric (P := Gap07.support) (fun t u v => by
    simp only [Gap07.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap07.weight, Gap07.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

theorem mirror08 : Symmetric Gap08.witness :=
  induced_symmetric (P := Gap08.support) (fun t u v => by
    simp only [Gap08.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap08.weight, Gap08.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

theorem mirror09 : Symmetric Gap09.witness :=
  induced_symmetric (P := Gap09.support) (fun t u v => by
    simp only [Gap09.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap09.weight, Gap09.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

theorem mirror10 : Symmetric Gap10.witness :=
  induced_symmetric (P := Gap10.support) (fun t u v => by
    simp only [Gap10.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap10.weight, Gap10.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

theorem mirror11 : Symmetric Gap11.witness :=
  induced_symmetric (P := Gap11.support) (fun t u v => by
    simp only [Gap11.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap11.weight, Gap11.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

theorem mirror12 : Symmetric Gap12.witness :=
  induced_symmetric (P := Gap12.support) (fun t u v => by
    simp only [Gap12.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap12.weight, Gap12.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

theorem mirror13 : Symmetric Gap13.witness :=
  induced_symmetric (P := Gap13.support) (fun t u v => by
    simp only [Gap13.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap13.weight, Gap13.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

theorem mirror14 : Symmetric Gap14.witness :=
  induced_symmetric (P := Gap14.support) (fun t u v => by
    simp only [Gap14.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap14.weight, Gap14.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

theorem mirror15 : Symmetric Gap15.witness :=
  induced_symmetric (P := Gap15.support) (fun t u v => by
    simp only [Gap15.support, order1, order2, order3, order4, order5, order6, order9,
      order10, order11, linear_add, linear_atom, Gap15.weight, Gap15.coefficient, zero_mul,
      rad0,rad2,rad4,rad6,rad8,rad10]) _ _ _

structure LeftPrices : Prop where
  p00 : Left Gap00.witness Gap01.witness start (-94/1000) (66226617853252/10^14)
  p01 : Left Gap01.witness Gap02.witness (-94/1000) (-48/1000) (67604614578064/10^14)
  p02 : Left Gap02.witness Gap03.witness (-48/1000) (-2/1000) (69072370499442/10^14)
  p03 : Left Gap03.witness Gap04.witness (-2/1000) (44/1000) (70640073330085/10^14)
  p04 : Left Gap04.witness Gap05.witness (44/1000) (90/1000) (72319606767546/10^14)
  p05 : Left Gap05.witness Gap06.witness (90/1000) (136/1000) (74124931666110/10^14)
  p06 : Left Gap06.witness Gap07.witness (136/1000) (182/1000) (76072577431273/10^14)
  p07 : Left Gap07.witness Gap08.witness (182/1000) (228/1000) (78182283400095/10^14)
  p08 : Left Gap08.witness Gap09.witness (228/1000) (274/1000) (80477847497456/10^14)
  p09 : Left Gap09.witness Gap10.witness (274/1000) (320/1000) (82988266288661/10^14)
  p10 : Left Gap10.witness Gap11.witness (320/1000) (366/1000) (85749292571254/10^14)
  p11 : Left Gap11.witness Gap12.witness (366/1000) (412/1000) (88805604165673/10^14)
  p12 : Left Gap12.witness Gap13.witness (412/1000) (458/1000) (92213889195414/10^14)
  p13 : Left Gap13.witness Gap14.witness (458/1000) (504/1000) (96047343799412/10^14)
  p14 : Left Gap14.witness Gap15.witness (504/1000) stop (100402416112812/10^14)

theorem LeftPrices.both (h : LeftPrices) : Prices where
  p00 := both_orientations mirror00 mirror01 h.p00
  p01 := both_orientations mirror01 mirror02 h.p01
  p02 := both_orientations mirror02 mirror03 h.p02
  p03 := both_orientations mirror03 mirror04 h.p03
  p04 := both_orientations mirror04 mirror05 h.p04
  p05 := both_orientations mirror05 mirror06 h.p05
  p06 := both_orientations mirror06 mirror07 h.p06
  p07 := both_orientations mirror07 mirror08 h.p07
  p08 := both_orientations mirror08 mirror09 h.p08
  p09 := both_orientations mirror09 mirror10 h.p09
  p10 := both_orientations mirror10 mirror11 h.p10
  p11 := both_orientations mirror11 mirror12 h.p11
  p12 := both_orientations mirror12 mirror13 h.p12
  p13 := both_orientations mirror13 mirror14 h.p13
  p14 := both_orientations mirror14 mirror15 h.p14

theorem upper_ordered {Y : Config} {s : Nat} {A : Drawing.Atlas}
    (ha : admissible Y) (hs : stationary Y) (hy : realizes Y s) (hu : energy Y ≤ U)
    (hp : LeftPrices) (hc : Anchors.Local.Ordered)
    (hA : A.Regular) (hr : reads A s) (ho : angularOrder A Y) :
    Pilot.Upper Y s :=
  hc.unordered.upper ha hs hy hu hp.both hA hr ho

end
end T17.Labels.Gap

