import T17.MapWalkSliceH2_0
import T17.MapWalkSliceT1
import T17.MapWalkFamilyRate
import T17.Screen6HullLayout
import CAPNumeral.Hex
import T17.MapWalkSubset

namespace T17.Maps.Walk.Family
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def pack2_0 : List Graph := [88922375390264430549945940609547435525104,
  143408770386868237147510440549404230309360,
  143408770386868237147805588454583583135088,
  99852637805581830893853747859130691896816,
  99852627420988113824198490798138033460720]
theorem pack2_0_ok : DoneBy familyKeys pack2_0 := (.cons h2610_root (.cons h4063_root (.cons h4066_root (.cons h4087_root (.cons h4088_root .nil)))))
theorem family2 : DoneBy familyKeys (allRows high1 active1) :=
  pack2_0_ok.change (by decide +kernel)

end T17.Maps.Walk.Family
#print axioms T17.Maps.Walk.Family.family2
