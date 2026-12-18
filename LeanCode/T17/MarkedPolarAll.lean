import T17.MarkedPolar

/-! C08. Check all eleven polar minorants on the full marked bands. -/
namespace T17.Anchors.MarkCode
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

theorem polar_all : ∀ n : Fin 11, polarOK n = true := by decide +kernel
#print axioms polar_all
end T17.Anchors.MarkCode
