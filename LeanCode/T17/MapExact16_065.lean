import T17.MapSection16_065
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_65_0 : leaf16_65_0.compact = true := by decide +kernel
theorem rootleaf16_65_0 : leaf16_65_0.inRoots := high_row leaf16_65_0 high65 65 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_65_1 : leaf16_65_1.compact = true := by decide +kernel
theorem rootleaf16_65_1 : leaf16_65_1.inRoots := high_row leaf16_65_1 high65 65 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_65_2 : leaf16_65_2.compact = true := by decide +kernel
theorem rootleaf16_65_2 : leaf16_65_2.inRoots := high_row leaf16_65_2 high65 65 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_65_3 : leaf16_65_3.compact = true := by decide +kernel
theorem rootleaf16_65_3 : leaf16_65_3.inRoots := high_row leaf16_65_3 high65 65 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_65_4 : leaf16_65_4.compact = true := by decide +kernel
theorem rootleaf16_65_4 : leaf16_65_4.inRoots := high_row leaf16_65_4 high65 65 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_65_5 : leaf16_65_5.compact = true := by decide +kernel
theorem rootleaf16_65_5 : leaf16_65_5.inRoots := high_row leaf16_65_5 high65 65 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_65_6 : leaf16_65_6.compact = true := by decide +kernel
theorem rootleaf16_65_6 : leaf16_65_6.inRoots := high_row leaf16_65_6 high65 65 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_65_7 : leaf16_65_7.compact = true := by decide +kernel
theorem rootleaf16_65_7 : leaf16_65_7.inRoots := high_row leaf16_65_7 high65 65 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_65_8 : leaf16_65_8.compact = true := by decide +kernel
theorem rootleaf16_65_8 : leaf16_65_8.inRoots := high_row leaf16_65_8 high65 65 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_65_9 : leaf16_65_9.compact = true := by decide +kernel
theorem rootleaf16_65_9 : leaf16_65_9.inRoots := high_row leaf16_65_9 high65 65 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_65_10 : leaf16_65_10.compact = true := by decide +kernel
theorem rootleaf16_65_10 : leaf16_65_10.inRoots := high_row leaf16_65_10 high65 65 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_65_11 : leaf16_65_11.compact = true := by decide +kernel
theorem rootleaf16_65_11 : leaf16_65_11.inRoots := high_row leaf16_65_11 high65 65 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_65_12 : leaf16_65_12.compact = true := by decide +kernel
theorem rootleaf16_65_12 : leaf16_65_12.inRoots := high_row leaf16_65_12 high65 65 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_65_13 : leaf16_65_13.compact = true := by decide +kernel
theorem rootleaf16_65_13 : leaf16_65_13.inRoots := high_row leaf16_65_13 high65 65 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_65_14 : leaf16_65_14.compact = true := by decide +kernel
theorem rootleaf16_65_14 : leaf16_65_14.inRoots := high_row leaf16_65_14 high65 65 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_65_15 : leaf16_65_15.compact = true := by decide +kernel
theorem rootleaf16_65_15 : leaf16_65_15.inRoots := high_row leaf16_65_15 high65 65 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_65 : tier16_65.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_65_0,coverleaf16_65_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_65_2,coverleaf16_65_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_65_4,coverleaf16_65_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_65_6,coverleaf16_65_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_65_8,coverleaf16_65_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_65_10,coverleaf16_65_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_65_12,coverleaf16_65_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_65_14,coverleaf16_65_15⟩)⟩)⟩)⟩)
theorem rooted16_65 : tier16_65.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_65_0 rootleaf16_65_1) (Bank.branchRoots rootleaf16_65_2 rootleaf16_65_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_65_4 rootleaf16_65_5) (Bank.branchRoots rootleaf16_65_6 rootleaf16_65_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_65_8 rootleaf16_65_9) (Bank.branchRoots rootleaf16_65_10 rootleaf16_65_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_65_12 rootleaf16_65_13) (Bank.branchRoots rootleaf16_65_14 rootleaf16_65_15))))
end T17.Maps.Layers
