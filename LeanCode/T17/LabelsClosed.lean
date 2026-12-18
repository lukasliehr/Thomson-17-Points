import T17.LabelsJoin00
import T17.LabelsJoin01
import T17.LabelsJoin02
import T17.LabelsJoin03
import T17.LabelsJoin04
import T17.LabelsJoin05
import T17.LabelsJoin06
import T17.LabelsJoin07
import T17.LabelsJoin08
import T17.LabelsJoin09
import T17.LabelsJoin10
import T17.LabelsJoin11
import T17.LabelsJoin12
import T17.LabelsJoin13
import T17.LabelsJoin14

/-! C03. All fifteen interpolated gap prices and both orientations,
using all sixteen completed Legendre minorants. -/
namespace T17.Labels
open T17.Separation
noncomputable section

theorem gap_polynomials : Gap.Polynomials where
  p00 := Price00.verified
  p01 := Price01.verified
  p02 := Price02.verified
  p03 := Price03.verified
  p04 := Price04.verified
  p05 := Price05.verified
  p06 := Price06.verified
  p07 := Price07.verified
  p08 := Price08.verified
  p09 := Price09.verified
  p10 := Price10.verified
  p11 := Price11.verified
  p12 := Price12.verified
  p13 := Price13.verified
  p14 := Price14.verified

theorem gap_covered : Gap.Covered Gap.start Gap.stop :=
  Gap.coverage gap_polynomials.left.both

theorem C03_gap {Y : Config} {s : Nat} (ha : admissible Y) (hs : stationary Y)
    (hy : realizes Y s) (hu : energy Y ≤ U) : Anchors.separationGap Y s :=
  Gap.gap_of_covered ha hs hy (Anchors.cap_from_energy ha hs hu) hu gap_covered

theorem A11_upper {Y : Config} {s : Nat} {A : Drawing.Atlas}
    (ha : admissible Y) (hs : stationary Y) (hy : realizes Y s) (hu : energy Y ≤ U)
    (hc : Anchors.Local.Ordered)
    (hA : A.Regular) (hr : reads A s) (ho : angularOrder A Y) :
    Pilot.Upper Y s :=
  Gap.upper_polynomial ha hs hy hu gap_polynomials hc hA hr ho

end
end T17.Labels

