import T17.PackedV34Data

namespace T17.V34Batch
open T17.Trees
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

def batch11 : List (Op ℕ) := [
  .split 75 22 false,
  .split 1 21 false,
  .split 76 22 false,
  .split 133 23 false,
  .split 105 22 false,
  .split 107 23 false,
  .split 115 23 false,
  .split 117 23 false,
  .split 135 23 false,
  .split 31 6 false,
  .split 70 8 true,
  .split 59 8 true,
  .split 116 8 true,
  .split 121 22 false,
  .split 62 8 true,
  .split 60 7 true
]

theorem accepted11 : batch11.all good = true := by decide +kernel

end T17.V34Batch
