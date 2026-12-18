import T17.TreeUpperData

namespace T17.Upper
open T17.V34Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

theorem check_0 :
    T17.Packed.Bern.checkRows (fun l k => T17.Packed.unpack
      (extra 0 (match k with | none => 0 | some i => i.val + 1)) l)
      806225774 836660027 = true := by decide +kernel

theorem check_6 :
    T17.Packed.Bern.checkRows (fun l k => T17.Packed.unpack
      (extra 6 (match k with | none => 0 | some i => i.val + 1)) l)
      806225774 1157583691 = true := by decide +kernel

theorem check_8 :
    T17.Packed.Bern.checkRows (fun l k => T17.Packed.unpack
      (extra 8 (match k with | none => 0 | some i => i.val + 1)) l)
      774596669 806225775 = true := by decide +kernel

theorem check_9 :
    T17.Packed.Bern.checkRows (fun l k => T17.Packed.unpack
      (extra 9 (match k with | none => 0 | some i => i.val + 1)) l)
      774596669 1157583691 = true := by decide +kernel

theorem check_10 :
    T17.Packed.Bern.checkRows (fun l k => T17.Packed.unpack
      (extra 10 (match k with | none => 0 | some i => i.val + 1)) l)
      729383301 774596670 = true := by decide +kernel

end T17.Upper
