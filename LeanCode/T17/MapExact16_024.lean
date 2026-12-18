import T17.MapSection16_024
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_24_0 : leaf16_24_0.compact = true := by decide +kernel
theorem rootleaf16_24_0 : leaf16_24_0.inRoots := high_row leaf16_24_0 high24 24 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_24_1 : leaf16_24_1.compact = true := by decide +kernel
theorem rootleaf16_24_1 : leaf16_24_1.inRoots := high_row leaf16_24_1 high24 24 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_24_2 : leaf16_24_2.compact = true := by decide +kernel
theorem rootleaf16_24_2 : leaf16_24_2.inRoots := high_row leaf16_24_2 high24 24 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_24_3 : leaf16_24_3.compact = true := by decide +kernel
theorem rootleaf16_24_3 : leaf16_24_3.inRoots := high_row leaf16_24_3 high24 24 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_24_4 : leaf16_24_4.compact = true := by decide +kernel
theorem rootleaf16_24_4 : leaf16_24_4.inRoots := high_row leaf16_24_4 high24 24 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_24_5 : leaf16_24_5.compact = true := by decide +kernel
theorem rootleaf16_24_5 : leaf16_24_5.inRoots := high_row leaf16_24_5 high24 24 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_24_6 : leaf16_24_6.compact = true := by decide +kernel
theorem rootleaf16_24_6 : leaf16_24_6.inRoots := high_row leaf16_24_6 high24 24 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_24_7 : leaf16_24_7.compact = true := by decide +kernel
theorem rootleaf16_24_7 : leaf16_24_7.inRoots := high_row leaf16_24_7 high24 24 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_24_8 : leaf16_24_8.compact = true := by decide +kernel
theorem rootleaf16_24_8 : leaf16_24_8.inRoots := high_row leaf16_24_8 high24 24 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_24_9 : leaf16_24_9.compact = true := by decide +kernel
theorem rootleaf16_24_9 : leaf16_24_9.inRoots := high_row leaf16_24_9 high24 24 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_24_10 : leaf16_24_10.compact = true := by decide +kernel
theorem rootleaf16_24_10 : leaf16_24_10.inRoots := high_row leaf16_24_10 high24 24 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_24_11 : leaf16_24_11.compact = true := by decide +kernel
theorem rootleaf16_24_11 : leaf16_24_11.inRoots := high_row leaf16_24_11 high24 24 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_24_12 : leaf16_24_12.compact = true := by decide +kernel
theorem rootleaf16_24_12 : leaf16_24_12.inRoots := high_row leaf16_24_12 high24 24 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_24_13 : leaf16_24_13.compact = true := by decide +kernel
theorem rootleaf16_24_13 : leaf16_24_13.inRoots := high_row leaf16_24_13 high24 24 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_24_14 : leaf16_24_14.compact = true := by decide +kernel
theorem rootleaf16_24_14 : leaf16_24_14.inRoots := high_row leaf16_24_14 high24 24 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_24_15 : leaf16_24_15.compact = true := by decide +kernel
theorem rootleaf16_24_15 : leaf16_24_15.inRoots := high_row leaf16_24_15 high24 24 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_24 : tier16_24.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_24_0,coverleaf16_24_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_24_2,coverleaf16_24_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_24_4,coverleaf16_24_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_24_6,coverleaf16_24_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_24_8,coverleaf16_24_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_24_10,coverleaf16_24_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_24_12,coverleaf16_24_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_24_14,coverleaf16_24_15⟩)⟩)⟩)⟩)
theorem rooted16_24 : tier16_24.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_24_0 rootleaf16_24_1) (Bank.branchRoots rootleaf16_24_2 rootleaf16_24_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_24_4 rootleaf16_24_5) (Bank.branchRoots rootleaf16_24_6 rootleaf16_24_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_24_8 rootleaf16_24_9) (Bank.branchRoots rootleaf16_24_10 rootleaf16_24_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_24_12 rootleaf16_24_13) (Bank.branchRoots rootleaf16_24_14 rootleaf16_24_15))))
end T17.Maps.Layers
