import T17.MapZero
import T17.ScreenKeys0

/-! Deficit zero is shared bit for bit by the graph and pricing checks. -/
namespace T17.Maps
open T17.Screen5
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
theorem front0_eq : front0 = keysOf Keys0.before := by decide +kernel
theorem keep0_eq : Rank.Screen0.keep = keysOf Keys0.after := by decide +kernel
theorem top0_eq : D0.top = keysOf Keys0.finalRows := by decide +kernel
end T17.Maps
#print axioms T17.Maps.front0_eq

