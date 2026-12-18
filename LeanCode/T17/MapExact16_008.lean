import T17.MapSection16_008
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_8_0 : leaf16_8_0.compact = true := by decide +kernel
theorem rootleaf16_8_0 : leaf16_8_0.inRoots := high_row leaf16_8_0 high8 8 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_8_1 : leaf16_8_1.compact = true := by decide +kernel
theorem rootleaf16_8_1 : leaf16_8_1.inRoots := high_row leaf16_8_1 high8 8 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_8_2 : leaf16_8_2.compact = true := by decide +kernel
theorem rootleaf16_8_2 : leaf16_8_2.inRoots := high_row leaf16_8_2 high8 8 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_8_3 : leaf16_8_3.compact = true := by decide +kernel
theorem rootleaf16_8_3 : leaf16_8_3.inRoots := high_row leaf16_8_3 high8 8 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_8_4 : leaf16_8_4.compact = true := by decide +kernel
theorem rootleaf16_8_4 : leaf16_8_4.inRoots := high_row leaf16_8_4 high8 8 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_8_5 : leaf16_8_5.compact = true := by decide +kernel
theorem rootleaf16_8_5 : leaf16_8_5.inRoots := high_row leaf16_8_5 high8 8 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_8_6 : leaf16_8_6.compact = true := by decide +kernel
theorem rootleaf16_8_6 : leaf16_8_6.inRoots := high_row leaf16_8_6 high8 8 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_8_7 : leaf16_8_7.compact = true := by decide +kernel
theorem rootleaf16_8_7 : leaf16_8_7.inRoots := high_row leaf16_8_7 high8 8 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_8_8 : leaf16_8_8.compact = true := by decide +kernel
theorem rootleaf16_8_8 : leaf16_8_8.inRoots := high_row leaf16_8_8 high8 8 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_8_9 : leaf16_8_9.compact = true := by decide +kernel
theorem rootleaf16_8_9 : leaf16_8_9.inRoots := high_row leaf16_8_9 high8 8 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_8_10 : leaf16_8_10.compact = true := by decide +kernel
theorem rootleaf16_8_10 : leaf16_8_10.inRoots := high_row leaf16_8_10 high8 8 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_8_11 : leaf16_8_11.compact = true := by decide +kernel
theorem rootleaf16_8_11 : leaf16_8_11.inRoots := high_row leaf16_8_11 high8 8 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_8_12 : leaf16_8_12.compact = true := by decide +kernel
theorem rootleaf16_8_12 : leaf16_8_12.inRoots := high_row leaf16_8_12 high8 8 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_8_13 : leaf16_8_13.compact = true := by decide +kernel
theorem rootleaf16_8_13 : leaf16_8_13.inRoots := high_row leaf16_8_13 high8 8 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_8_14 : leaf16_8_14.compact = true := by decide +kernel
theorem rootleaf16_8_14 : leaf16_8_14.inRoots := high_row leaf16_8_14 high8 8 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_8_15 : leaf16_8_15.compact = true := by decide +kernel
theorem rootleaf16_8_15 : leaf16_8_15.inRoots := high_row leaf16_8_15 high8 8 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_8 : tier16_8.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_8_0,coverleaf16_8_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_8_2,coverleaf16_8_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_8_4,coverleaf16_8_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_8_6,coverleaf16_8_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_8_8,coverleaf16_8_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_8_10,coverleaf16_8_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_8_12,coverleaf16_8_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_8_14,coverleaf16_8_15⟩)⟩)⟩)⟩)
theorem rooted16_8 : tier16_8.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_8_0 rootleaf16_8_1) (Bank.branchRoots rootleaf16_8_2 rootleaf16_8_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_8_4 rootleaf16_8_5) (Bank.branchRoots rootleaf16_8_6 rootleaf16_8_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_8_8 rootleaf16_8_9) (Bank.branchRoots rootleaf16_8_10 rootleaf16_8_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_8_12 rootleaf16_8_13) (Bank.branchRoots rootleaf16_8_14 rootleaf16_8_15))))
end T17.Maps.Layers
