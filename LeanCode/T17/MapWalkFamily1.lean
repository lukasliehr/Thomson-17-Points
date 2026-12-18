import T17.MapWalkSliceT0
import T17.MapWalkFamilyRate
import T17.Screen6HullLayout
import CAPNumeral.Hex
import T17.MapWalkSubset

namespace T17.Maps.Walk.Family
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
theorem family1 : DoneBy familyKeys (allRows high0 active0) :=
  (DoneBy.nil (ts := familyKeys)).change (by decide +kernel)

end T17.Maps.Walk.Family
#print axioms T17.Maps.Walk.Family.family1
