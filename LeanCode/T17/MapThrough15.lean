import T17.MapThrough14
import T17.MapChecked14

namespace T17.Maps.Layers
set_option maxHeartbeats 15000000
set_option maxRecDepth 40000

theorem link14 : output13 = input14.map Row.g := by decide +kernel
theorem through15 : Chain 15 output14 :=
  Chain.step (by rw [← link14]; exact through14) complete14

theorem reach15 : Covers 15 output14 :=
  Covers.extend (by rw [← link14]; exact reach14) (by decide) checked14

theorem layer14_counts :
    output14.length = 6244 ∧ input14.length = 1357 ∧
    (input14.map fun r => (r.rings.map fun w => w.replies.length).sum).sum = 118840 :=
  by decide +kernel

end T17.Maps.Layers
#print axioms T17.Maps.Layers.reach15

