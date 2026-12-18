import T17.Screen6HullData
namespace T17.PriceHull
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option Elab.async false

theorem check_2 :
    T17.Packed.Bern.checkRows (fun l k => T17.Packed.unpack
      (extra 2 (match k with | none => 0 | some i => i.val + 1)) l)
      1224744871 2000000001 = true := by decide +kernel

end T17.PriceHull
