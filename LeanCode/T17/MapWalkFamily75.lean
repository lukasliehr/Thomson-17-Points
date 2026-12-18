import T17.MapWalkSliceH75_0
import T17.MapWalkSliceT74
import T17.MapWalkFamilyRate
import T17.Screen6HullLayout
import CAPNumeral.Hex
import T17.MapWalkSubset

namespace T17.Maps.Walk.Family
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def pack75_0 : List Graph := [99809438629057796018467311413796698623064,
  99809438629057795980688379550839536917592]
theorem pack75_0_ok : DoneBy familyKeys pack75_0 := (.cons h150790_root (.cons h150791_root .nil))
theorem family75 : DoneBy familyKeys (allRows high74 active74) :=
  pack75_0_ok.change (by decide +kernel)

end T17.Maps.Walk.Family
#print axioms T17.Maps.Walk.Family.family75
