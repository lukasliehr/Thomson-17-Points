import T17.MapSection16_058
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_58_0 : leaf16_58_0.compact = true := by decide +kernel
theorem rootleaf16_58_0 : leaf16_58_0.inRoots := high_row leaf16_58_0 high58 58 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_58_1 : leaf16_58_1.compact = true := by decide +kernel
theorem rootleaf16_58_1 : leaf16_58_1.inRoots := high_row leaf16_58_1 high58 58 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_58_2 : leaf16_58_2.compact = true := by decide +kernel
theorem rootleaf16_58_2 : leaf16_58_2.inRoots := high_row leaf16_58_2 high58 58 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_58_3 : leaf16_58_3.compact = true := by decide +kernel
theorem rootleaf16_58_3 : leaf16_58_3.inRoots := high_row leaf16_58_3 high58 58 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_58_4 : leaf16_58_4.compact = true := by decide +kernel
theorem rootleaf16_58_4 : leaf16_58_4.inRoots := high_row leaf16_58_4 high58 58 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_58_5 : leaf16_58_5.compact = true := by decide +kernel
theorem rootleaf16_58_5 : leaf16_58_5.inRoots := high_row leaf16_58_5 high58 58 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_58_6 : leaf16_58_6.compact = true := by decide +kernel
theorem rootleaf16_58_6 : leaf16_58_6.inRoots := high_row leaf16_58_6 high58 58 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_58_7 : leaf16_58_7.compact = true := by decide +kernel
theorem rootleaf16_58_7 : leaf16_58_7.inRoots := high_row leaf16_58_7 high58 58 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_58_8 : leaf16_58_8.compact = true := by decide +kernel
theorem rootleaf16_58_8 : leaf16_58_8.inRoots := high_row leaf16_58_8 high58 58 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_58_9 : leaf16_58_9.compact = true := by decide +kernel
theorem rootleaf16_58_9 : leaf16_58_9.inRoots := high_row leaf16_58_9 high58 58 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_58_10 : leaf16_58_10.compact = true := by decide +kernel
theorem rootleaf16_58_10 : leaf16_58_10.inRoots := high_row leaf16_58_10 high58 58 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_58_11 : leaf16_58_11.compact = true := by decide +kernel
theorem rootleaf16_58_11 : leaf16_58_11.inRoots := high_row leaf16_58_11 high58 58 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_58_12 : leaf16_58_12.compact = true := by decide +kernel
theorem rootleaf16_58_12 : leaf16_58_12.inRoots := high_row leaf16_58_12 high58 58 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_58_13 : leaf16_58_13.compact = true := by decide +kernel
theorem rootleaf16_58_13 : leaf16_58_13.inRoots := high_row leaf16_58_13 high58 58 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_58_14 : leaf16_58_14.compact = true := by decide +kernel
theorem rootleaf16_58_14 : leaf16_58_14.inRoots := high_row leaf16_58_14 high58 58 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_58_15 : leaf16_58_15.compact = true := by decide +kernel
theorem rootleaf16_58_15 : leaf16_58_15.inRoots := high_row leaf16_58_15 high58 58 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_58 : tier16_58.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_58_0,coverleaf16_58_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_58_2,coverleaf16_58_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_58_4,coverleaf16_58_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_58_6,coverleaf16_58_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_58_8,coverleaf16_58_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_58_10,coverleaf16_58_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_58_12,coverleaf16_58_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_58_14,coverleaf16_58_15⟩)⟩)⟩)⟩)
theorem rooted16_58 : tier16_58.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_58_0 rootleaf16_58_1) (Bank.branchRoots rootleaf16_58_2 rootleaf16_58_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_58_4 rootleaf16_58_5) (Bank.branchRoots rootleaf16_58_6 rootleaf16_58_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_58_8 rootleaf16_58_9) (Bank.branchRoots rootleaf16_58_10 rootleaf16_58_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_58_12 rootleaf16_58_13) (Bank.branchRoots rootleaf16_58_14 rootleaf16_58_15))))
end T17.Maps.Layers
