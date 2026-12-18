import T17.MapWalkSliceH4_0
import T17.MapWalkSliceT3
import T17.MapWalkFamilyRate
import T17.Screen6HullLayout
import CAPNumeral.Hex
import T17.MapWalkSubset

namespace T17.Maps.Walk.Family
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def pack4_0 : List Graph := [144048118749692996707366011077812599914996,
  144048118749376084057308953727438457668084,
  144048118830505722471915635423227395703284]
theorem pack4_0_ok : DoneBy familyKeys pack4_0 := (.cons h6184_root (.cons h6198_root (.cons h6259_root .nil)))
theorem family4 : DoneBy familyKeys (allRows high3 active3) :=
  pack4_0_ok.change (by decide +kernel)

end T17.Maps.Walk.Family
#print axioms T17.Maps.Walk.Family.family4
