import T17.LabelsGap0
import T17.LabelsGap1
import T17.LabelsGap2
import T17.LabelsGap3
import T17.LabelsGapPrice

/-! The 16 C03 endpoint completions and the 15 remaining price inequalities.
Every entry is used with its exact adjacent closed band. -/
namespace T17.Labels.Gap
open T17.Separation
noncomputable section

structure Prices : Prop where
  p00 : PriceTest Gap00.witness Gap01.witness start (-94/1000) (66226617853252/10^14)
  p01 : PriceTest Gap01.witness Gap02.witness (-94/1000) (-48/1000) (67604614578064/10^14)
  p02 : PriceTest Gap02.witness Gap03.witness (-48/1000) (-2/1000) (69072370499442/10^14)
  p03 : PriceTest Gap03.witness Gap04.witness (-2/1000) (44/1000) (70640073330085/10^14)
  p04 : PriceTest Gap04.witness Gap05.witness (44/1000) (90/1000) (72319606767546/10^14)
  p05 : PriceTest Gap05.witness Gap06.witness (90/1000) (136/1000) (74124931666110/10^14)
  p06 : PriceTest Gap06.witness Gap07.witness (136/1000) (182/1000) (76072577431273/10^14)
  p07 : PriceTest Gap07.witness Gap08.witness (182/1000) (228/1000) (78182283400095/10^14)
  p08 : PriceTest Gap08.witness Gap09.witness (228/1000) (274/1000) (80477847497456/10^14)
  p09 : PriceTest Gap09.witness Gap10.witness (274/1000) (320/1000) (82988266288661/10^14)
  p10 : PriceTest Gap10.witness Gap11.witness (320/1000) (366/1000) (85749292571254/10^14)
  p11 : PriceTest Gap11.witness Gap12.witness (366/1000) (412/1000) (88805604165673/10^14)
  p12 : PriceTest Gap12.witness Gap13.witness (412/1000) (458/1000) (92213889195414/10^14)
  p13 : PriceTest Gap13.witness Gap14.witness (458/1000) (504/1000) (96047343799412/10^14)
  p14 : PriceTest Gap14.witness Gap15.witness (504/1000) stop (100402416112812/10^14)

set_option maxHeartbeats 3000000 in
theorem coverage (pr : Prices) : Covered start stop :=
  have t00 : Covered start (-94/1000) :=
    interval Gap00.completion Gap01.completion
      (price_cell (by norm_num [start]) (by norm_num [start])
        (by norm_num)
        (by norm_num [Gap00.witness,induced])
        (by norm_num [Gap01.witness,induced])
        (by norm_num [start]) pr.p00)
  have t01 : Covered (-94/1000) (-48/1000) :=
    interval Gap01.completion Gap02.completion
      (price_cell (by norm_num) (by norm_num)
        (by norm_num)
        (by norm_num [Gap01.witness,induced])
        (by norm_num [Gap02.witness,induced])
        (by norm_num) pr.p01)
  have t02 : Covered (-48/1000) (-2/1000) :=
    interval Gap02.completion Gap03.completion
      (price_cell (by norm_num) (by norm_num)
        (by norm_num)
        (by norm_num [Gap02.witness,induced])
        (by norm_num [Gap03.witness,induced])
        (by norm_num) pr.p02)
  have t03 : Covered (-2/1000) (44/1000) :=
    interval Gap03.completion Gap04.completion
      (price_cell (by norm_num) (by norm_num)
        (by norm_num)
        (by norm_num [Gap03.witness,induced])
        (by norm_num [Gap04.witness,induced])
        (by norm_num) pr.p03)
  have t04 : Covered (44/1000) (90/1000) :=
    interval Gap04.completion Gap05.completion
      (price_cell (by norm_num) (by norm_num)
        (by norm_num)
        (by norm_num [Gap04.witness,induced])
        (by norm_num [Gap05.witness,induced])
        (by norm_num) pr.p04)
  have t05 : Covered (90/1000) (136/1000) :=
    interval Gap05.completion Gap06.completion
      (price_cell (by norm_num) (by norm_num)
        (by norm_num)
        (by norm_num [Gap05.witness,induced])
        (by norm_num [Gap06.witness,induced])
        (by norm_num) pr.p05)
  have t06 : Covered (136/1000) (182/1000) :=
    interval Gap06.completion Gap07.completion
      (price_cell (by norm_num) (by norm_num)
        (by norm_num)
        (by norm_num [Gap06.witness,induced])
        (by norm_num [Gap07.witness,induced])
        (by norm_num) pr.p06)
  have t07 : Covered (182/1000) (228/1000) :=
    interval Gap07.completion Gap08.completion
      (price_cell (by norm_num) (by norm_num)
        (by norm_num)
        (by norm_num [Gap07.witness,induced])
        (by norm_num [Gap08.witness,induced])
        (by norm_num) pr.p07)
  have t08 : Covered (228/1000) (274/1000) :=
    interval Gap08.completion Gap09.completion
      (price_cell (by norm_num) (by norm_num)
        (by norm_num)
        (by norm_num [Gap08.witness,induced])
        (by norm_num [Gap09.witness,induced])
        (by norm_num) pr.p08)
  have t09 : Covered (274/1000) (320/1000) :=
    interval Gap09.completion Gap10.completion
      (price_cell (by norm_num) (by norm_num)
        (by norm_num)
        (by norm_num [Gap09.witness,induced])
        (by norm_num [Gap10.witness,induced])
        (by norm_num) pr.p09)
  have t10 : Covered (320/1000) (366/1000) :=
    interval Gap10.completion Gap11.completion
      (price_cell (by norm_num) (by norm_num)
        (by norm_num)
        (by norm_num [Gap10.witness,induced])
        (by norm_num [Gap11.witness,induced])
        (by norm_num) pr.p10)
  have t11 : Covered (366/1000) (412/1000) :=
    interval Gap11.completion Gap12.completion
      (price_cell (by norm_num) (by norm_num)
        (by norm_num)
        (by norm_num [Gap11.witness,induced])
        (by norm_num [Gap12.witness,induced])
        (by norm_num) pr.p11)
  have t12 : Covered (412/1000) (458/1000) :=
    interval Gap12.completion Gap13.completion
      (price_cell (by norm_num) (by norm_num)
        (by norm_num)
        (by norm_num [Gap12.witness,induced])
        (by norm_num [Gap13.witness,induced])
        (by norm_num) pr.p12)
  have t13 : Covered (458/1000) (504/1000) :=
    interval Gap13.completion Gap14.completion
      (price_cell (by norm_num) (by norm_num)
        (by norm_num)
        (by norm_num [Gap13.witness,induced])
        (by norm_num [Gap14.witness,induced])
        (by norm_num) pr.p13)
  have t14 : Covered (504/1000) stop :=
    interval Gap14.completion Gap15.completion
      (price_cell (by norm_num) (by norm_num [stop])
        (by norm_num [stop])
        (by norm_num [Gap14.witness,induced])
        (by norm_num [Gap15.witness,induced])
        (by norm_num) pr.p14)
  (join t00 (join t01 (join t02 (join t03 (join t04 (join t05 (join t06 (join t07 (join t08 (join t09 (join t10 (join t11 (join t12 (join t13 t14))))))))))))))

theorem separation {Y : Config} {s : Nat}
    (ha : admissible Y) (hs : stationary Y) (hy : realizes Y s)
    (hc : capped Y) (hu : energy Y ≤ U) (h : Prices) :
    Anchors.separationGap Y s :=
  gap_of_covered ha hs hy hc hu (coverage h)

theorem upper {Y : Config} {s : Nat} {A : Drawing.Atlas}
    (had : admissible Y) (hstat : stationary Y) (hy : realizes Y s) (hc : capped Y)
    (hu : energy Y ≤ U) (hp : Prices) (hz : Anchors.zeroChecks Y s)
    (ho : Anchors.oneChecks Y s) (ha : A.Regular) (hr : reads A s)
    (horder : angularOrder A Y) : Pilot.Upper Y s :=
  pilot_of_order had hy hc hu (separation had hstat hy hc hu hp) hz ho ha hr horder

end
end T17.Labels.Gap

