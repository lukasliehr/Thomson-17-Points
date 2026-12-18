import T17.MapSection16_066
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_66_0 : leaf16_66_0.compact = true := by decide +kernel
theorem rootleaf16_66_0 : leaf16_66_0.inRoots := high_row leaf16_66_0 high66 66 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_66_1 : leaf16_66_1.compact = true := by decide +kernel
theorem rootleaf16_66_1 : leaf16_66_1.inRoots := high_row leaf16_66_1 high66 66 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_66_2 : leaf16_66_2.compact = true := by decide +kernel
theorem rootleaf16_66_2 : leaf16_66_2.inRoots := high_row leaf16_66_2 high66 66 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_66_3 : leaf16_66_3.compact = true := by decide +kernel
theorem rootleaf16_66_3 : leaf16_66_3.inRoots := high_row leaf16_66_3 high66 66 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_66_4 : leaf16_66_4.compact = true := by decide +kernel
theorem rootleaf16_66_4 : leaf16_66_4.inRoots := high_row leaf16_66_4 high66 66 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_66_5 : leaf16_66_5.compact = true := by decide +kernel
theorem rootleaf16_66_5 : leaf16_66_5.inRoots := high_row leaf16_66_5 high66 66 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_66_6 : leaf16_66_6.compact = true := by decide +kernel
theorem rootleaf16_66_6 : leaf16_66_6.inRoots := high_row leaf16_66_6 high66 66 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_66_7 : leaf16_66_7.compact = true := by decide +kernel
theorem rootleaf16_66_7 : leaf16_66_7.inRoots := high_row leaf16_66_7 high66 66 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_66_8 : leaf16_66_8.compact = true := by decide +kernel
theorem rootleaf16_66_8 : leaf16_66_8.inRoots := high_row leaf16_66_8 high66 66 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_66_9 : leaf16_66_9.compact = true := by decide +kernel
theorem rootleaf16_66_9 : leaf16_66_9.inRoots := high_row leaf16_66_9 high66 66 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_66_10 : leaf16_66_10.compact = true := by decide +kernel
theorem rootleaf16_66_10 : leaf16_66_10.inRoots := high_row leaf16_66_10 high66 66 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_66_11 : leaf16_66_11.compact = true := by decide +kernel
theorem rootleaf16_66_11 : leaf16_66_11.inRoots := high_row leaf16_66_11 high66 66 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_66_12 : leaf16_66_12.compact = true := by decide +kernel
theorem rootleaf16_66_12 : leaf16_66_12.inRoots := high_row leaf16_66_12 high66 66 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_66_13 : leaf16_66_13.compact = true := by decide +kernel
theorem rootleaf16_66_13 : leaf16_66_13.inRoots := high_row leaf16_66_13 high66 66 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_66_14 : leaf16_66_14.compact = true := by decide +kernel
theorem rootleaf16_66_14 : leaf16_66_14.inRoots := high_row leaf16_66_14 high66 66 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_66_15 : leaf16_66_15.compact = true := by decide +kernel
theorem rootleaf16_66_15 : leaf16_66_15.inRoots := high_row leaf16_66_15 high66 66 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_66 : tier16_66.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_66_0,coverleaf16_66_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_66_2,coverleaf16_66_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_66_4,coverleaf16_66_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_66_6,coverleaf16_66_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_66_8,coverleaf16_66_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_66_10,coverleaf16_66_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_66_12,coverleaf16_66_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_66_14,coverleaf16_66_15⟩)⟩)⟩)⟩)
theorem rooted16_66 : tier16_66.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_66_0 rootleaf16_66_1) (Bank.branchRoots rootleaf16_66_2 rootleaf16_66_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_66_4 rootleaf16_66_5) (Bank.branchRoots rootleaf16_66_6 rootleaf16_66_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_66_8 rootleaf16_66_9) (Bank.branchRoots rootleaf16_66_10 rootleaf16_66_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_66_12 rootleaf16_66_13) (Bank.branchRoots rootleaf16_66_14 rootleaf16_66_15))))
end T17.Maps.Layers
