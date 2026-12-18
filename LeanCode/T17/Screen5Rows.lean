import T17.Screen5Data
namespace T17.Screen5
open T17.V34Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000
set_option Elab.async false

theorem check_0 :
    T17.Packed.Bern.checkRows (fun l k => T17.Packed.unpack
      (extra 0 (match k with | none => 0 | some i => i.val + 1)) l)
      729383301 938083152 = true := by decide +kernel
theorem check_4 :
    T17.Packed.Bern.checkRows (fun l k => T17.Packed.unpack
      (extra 4 (match k with | none => 0 | some i => i.val + 1)) l)
      1187434208 1887961865 = true := by decide +kernel
theorem check_6 :
    T17.Packed.Bern.checkRows (fun l k => T17.Packed.unpack
      (extra 6 (match k with | none => 0 | some i => i.val + 1)) l)
      1157583690 1862928456 = true := by decide +kernel
theorem check_7 :
    T17.Packed.Bern.checkRows (fun l k => T17.Packed.unpack
      (extra 7 (match k with | none => 0 | some i => i.val + 1)) l)
      1157583690 1858989000 = true := by decide +kernel
theorem check_8 :
    T17.Packed.Bern.checkRows (fun l k => T17.Packed.unpack
      (extra 8 (match k with | none => 0 | some i => i.val + 1)) l)
      1157583690 1856514569 = true := by decide +kernel
theorem check_9 :
    T17.Packed.Bern.checkRows (fun l k => T17.Packed.unpack
      (extra 9 (match k with | none => 0 | some i => i.val + 1)) l)
      1157583690 1854816059 = true := by decide +kernel

theorem rows_checked (i : Fin 11) : T17.Packed.Bern.checkRows (fun l k => T17.Packed.unpack
      (cols i.val (match k with | none => 0 | some j => j.val + 1)) l) (left i) (right i) = true := by
  fin_cases i
  · exact check_0
  · exact rows_6
  · exact rows_6
  · exact rows_0
  · exact check_4
  · exact rows_2
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact rows_1

end T17.Screen5
