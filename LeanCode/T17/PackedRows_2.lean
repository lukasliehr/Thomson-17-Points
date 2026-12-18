import T17.PackedV34Data
import T17.PackedBernCheck

namespace T17.V34Batch
open T17.Packed T17.Packed.Bern
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

theorem rows_2 :
    checkRows (fun j k => unpack (colData 2 (match k with | none => 0 | some i => i.val + 1)) j)
      1157583690 1870181236 = true := by decide +kernel

end T17.V34Batch
