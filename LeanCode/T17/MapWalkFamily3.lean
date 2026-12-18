import T17.MapWalkSliceH3_0
import T17.MapWalkSliceT2
import T17.MapWalkFamilyRate
import T17.Screen6HullLayout
import CAPNumeral.Hex
import T17.MapWalkSubset

namespace T17.Maps.Walk.Family
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def pack3_0 : List Graph := [143067812940542345026644219714184386013856,
  143408749617680803008199926429617936684528,
  143408749617680803008495074334797289510256,
  144047454135695104249429559174282723984372,
  144047454135695104249429559174282728178164]
theorem pack3_0_ok : DoneBy familyKeys pack3_0 := (.cons h4777_root (.cons h4801_root (.cons h4804_root (.cons h6119_root (.cons h6121_root .nil)))))
theorem family3 : DoneBy familyKeys (allRows high2 active2) :=
  pack3_0_ok.change (by decide +kernel)

end T17.Maps.Walk.Family
#print axioms T17.Maps.Walk.Family.family3
