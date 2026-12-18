import T17.MapSection16_073
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_73_0 : leaf16_73_0.compact = true := by decide +kernel
theorem rootleaf16_73_0 : leaf16_73_0.inRoots := high_row leaf16_73_0 high73 73 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_73_1 : leaf16_73_1.compact = true := by decide +kernel
theorem rootleaf16_73_1 : leaf16_73_1.inRoots := high_row leaf16_73_1 high73 73 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_73_2 : leaf16_73_2.compact = true := by decide +kernel
theorem rootleaf16_73_2 : leaf16_73_2.inRoots := high_row leaf16_73_2 high73 73 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_73_3 : leaf16_73_3.compact = true := by decide +kernel
theorem rootleaf16_73_3 : leaf16_73_3.inRoots := high_row leaf16_73_3 high73 73 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_73_4 : leaf16_73_4.compact = true := by decide +kernel
theorem rootleaf16_73_4 : leaf16_73_4.inRoots := high_row leaf16_73_4 high73 73 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_73_5 : leaf16_73_5.compact = true := by decide +kernel
theorem rootleaf16_73_5 : leaf16_73_5.inRoots := high_row leaf16_73_5 high73 73 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_73_6 : leaf16_73_6.compact = true := by decide +kernel
theorem rootleaf16_73_6 : leaf16_73_6.inRoots := high_row leaf16_73_6 high73 73 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_73_7 : leaf16_73_7.compact = true := by decide +kernel
theorem rootleaf16_73_7 : leaf16_73_7.inRoots := high_row leaf16_73_7 high73 73 7 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_73 : tier16_73.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_73_0,coverleaf16_73_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_73_2,coverleaf16_73_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_73_4,coverleaf16_73_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_73_6,coverleaf16_73_7⟩)⟩)⟩)
theorem rooted16_73 : tier16_73.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_73_0 rootleaf16_73_1) (Bank.branchRoots rootleaf16_73_2 rootleaf16_73_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_73_4 rootleaf16_73_5) (Bank.branchRoots rootleaf16_73_6 rootleaf16_73_7)))
end T17.Maps.Layers
