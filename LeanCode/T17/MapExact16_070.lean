import T17.MapSection16_070
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_70_0 : leaf16_70_0.compact = true := by decide +kernel
theorem rootleaf16_70_0 : leaf16_70_0.inRoots := high_row leaf16_70_0 high70 70 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_70_1 : leaf16_70_1.compact = true := by decide +kernel
theorem rootleaf16_70_1 : leaf16_70_1.inRoots := high_row leaf16_70_1 high70 70 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_70_2 : leaf16_70_2.compact = true := by decide +kernel
theorem rootleaf16_70_2 : leaf16_70_2.inRoots := high_row leaf16_70_2 high70 70 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_70_3 : leaf16_70_3.compact = true := by decide +kernel
theorem rootleaf16_70_3 : leaf16_70_3.inRoots := high_row leaf16_70_3 high70 70 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_70_4 : leaf16_70_4.compact = true := by decide +kernel
theorem rootleaf16_70_4 : leaf16_70_4.inRoots := high_row leaf16_70_4 high70 70 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_70_5 : leaf16_70_5.compact = true := by decide +kernel
theorem rootleaf16_70_5 : leaf16_70_5.inRoots := high_row leaf16_70_5 high70 70 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_70_6 : leaf16_70_6.compact = true := by decide +kernel
theorem rootleaf16_70_6 : leaf16_70_6.inRoots := high_row leaf16_70_6 high70 70 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_70_7 : leaf16_70_7.compact = true := by decide +kernel
theorem rootleaf16_70_7 : leaf16_70_7.inRoots := high_row leaf16_70_7 high70 70 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_70_8 : leaf16_70_8.compact = true := by decide +kernel
theorem rootleaf16_70_8 : leaf16_70_8.inRoots := high_row leaf16_70_8 high70 70 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_70_9 : leaf16_70_9.compact = true := by decide +kernel
theorem rootleaf16_70_9 : leaf16_70_9.inRoots := high_row leaf16_70_9 high70 70 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_70_10 : leaf16_70_10.compact = true := by decide +kernel
theorem rootleaf16_70_10 : leaf16_70_10.inRoots := high_row leaf16_70_10 high70 70 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_70_11 : leaf16_70_11.compact = true := by decide +kernel
theorem rootleaf16_70_11 : leaf16_70_11.inRoots := high_row leaf16_70_11 high70 70 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_70_12 : leaf16_70_12.compact = true := by decide +kernel
theorem rootleaf16_70_12 : leaf16_70_12.inRoots := high_row leaf16_70_12 high70 70 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_70_13 : leaf16_70_13.compact = true := by decide +kernel
theorem rootleaf16_70_13 : leaf16_70_13.inRoots := high_row leaf16_70_13 high70 70 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_70_14 : leaf16_70_14.compact = true := by decide +kernel
theorem rootleaf16_70_14 : leaf16_70_14.inRoots := high_row leaf16_70_14 high70 70 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_70_15 : leaf16_70_15.compact = true := by decide +kernel
theorem rootleaf16_70_15 : leaf16_70_15.inRoots := high_row leaf16_70_15 high70 70 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_70 : tier16_70.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_70_0,coverleaf16_70_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_70_2,coverleaf16_70_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_70_4,coverleaf16_70_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_70_6,coverleaf16_70_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_70_8,coverleaf16_70_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_70_10,coverleaf16_70_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_70_12,coverleaf16_70_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_70_14,coverleaf16_70_15⟩)⟩)⟩)⟩)
theorem rooted16_70 : tier16_70.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_70_0 rootleaf16_70_1) (Bank.branchRoots rootleaf16_70_2 rootleaf16_70_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_70_4 rootleaf16_70_5) (Bank.branchRoots rootleaf16_70_6 rootleaf16_70_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_70_8 rootleaf16_70_9) (Bank.branchRoots rootleaf16_70_10 rootleaf16_70_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_70_12 rootleaf16_70_13) (Bank.branchRoots rootleaf16_70_14 rootleaf16_70_15))))
end T17.Maps.Layers
