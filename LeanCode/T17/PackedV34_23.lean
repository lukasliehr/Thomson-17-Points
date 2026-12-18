import T17.PackedV34Data

namespace T17.V34Batch
open T17.Trees
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

def batch23 : List (Op ℕ) := [
  .split 67 22 false,
  .split 74 22 false,
  .split 115 23 false,
  .split 131 7 false,
  .split 28 23 false,
  .split 16 21 false,
  .split 107 23 false,
  .split 117 23 false,
  .split 59 8 true,
  .split 135 23 false,
  .split 71 7 true,
  .split 70 8 true,
  .split 31 6 false,
  .split 121 23 false,
  .split 116 8 true,
  .split 60 7 true
]

theorem accepted23 : batch23.all good = true := by decide +kernel

end T17.V34Batch
