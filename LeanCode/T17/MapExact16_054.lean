import T17.MapSection16_054
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_54_0 : leaf16_54_0.compact = true := by decide +kernel
theorem rootleaf16_54_0 : leaf16_54_0.inRoots := high_row leaf16_54_0 high54 54 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_54_1 : leaf16_54_1.compact = true := by decide +kernel
theorem rootleaf16_54_1 : leaf16_54_1.inRoots := high_row leaf16_54_1 high54 54 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_54_2 : leaf16_54_2.compact = true := by decide +kernel
theorem rootleaf16_54_2 : leaf16_54_2.inRoots := high_row leaf16_54_2 high54 54 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_54_3 : leaf16_54_3.compact = true := by decide +kernel
theorem rootleaf16_54_3 : leaf16_54_3.inRoots := high_row leaf16_54_3 high54 54 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_54_4 : leaf16_54_4.compact = true := by decide +kernel
theorem rootleaf16_54_4 : leaf16_54_4.inRoots := high_row leaf16_54_4 high54 54 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_54_5 : leaf16_54_5.compact = true := by decide +kernel
theorem rootleaf16_54_5 : leaf16_54_5.inRoots := high_row leaf16_54_5 high54 54 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_54_6 : leaf16_54_6.compact = true := by decide +kernel
theorem rootleaf16_54_6 : leaf16_54_6.inRoots := high_row leaf16_54_6 high54 54 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_54_7 : leaf16_54_7.compact = true := by decide +kernel
theorem rootleaf16_54_7 : leaf16_54_7.inRoots := high_row leaf16_54_7 high54 54 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_54_8 : leaf16_54_8.compact = true := by decide +kernel
theorem rootleaf16_54_8 : leaf16_54_8.inRoots := high_row leaf16_54_8 high54 54 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_54_9 : leaf16_54_9.compact = true := by decide +kernel
theorem rootleaf16_54_9 : leaf16_54_9.inRoots := high_row leaf16_54_9 high54 54 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_54_10 : leaf16_54_10.compact = true := by decide +kernel
theorem rootleaf16_54_10 : leaf16_54_10.inRoots := high_row leaf16_54_10 high54 54 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_54_11 : leaf16_54_11.compact = true := by decide +kernel
theorem rootleaf16_54_11 : leaf16_54_11.inRoots := high_row leaf16_54_11 high54 54 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_54_12 : leaf16_54_12.compact = true := by decide +kernel
theorem rootleaf16_54_12 : leaf16_54_12.inRoots := high_row leaf16_54_12 high54 54 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_54_13 : leaf16_54_13.compact = true := by decide +kernel
theorem rootleaf16_54_13 : leaf16_54_13.inRoots := high_row leaf16_54_13 high54 54 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_54_14 : leaf16_54_14.compact = true := by decide +kernel
theorem rootleaf16_54_14 : leaf16_54_14.inRoots := high_row leaf16_54_14 high54 54 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_54_15 : leaf16_54_15.compact = true := by decide +kernel
theorem rootleaf16_54_15 : leaf16_54_15.inRoots := high_row leaf16_54_15 high54 54 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_54 : tier16_54.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_54_0,coverleaf16_54_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_54_2,coverleaf16_54_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_54_4,coverleaf16_54_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_54_6,coverleaf16_54_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_54_8,coverleaf16_54_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_54_10,coverleaf16_54_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_54_12,coverleaf16_54_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_54_14,coverleaf16_54_15⟩)⟩)⟩)⟩)
theorem rooted16_54 : tier16_54.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_54_0 rootleaf16_54_1) (Bank.branchRoots rootleaf16_54_2 rootleaf16_54_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_54_4 rootleaf16_54_5) (Bank.branchRoots rootleaf16_54_6 rootleaf16_54_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_54_8 rootleaf16_54_9) (Bank.branchRoots rootleaf16_54_10 rootleaf16_54_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_54_12 rootleaf16_54_13) (Bank.branchRoots rootleaf16_54_14 rootleaf16_54_15))))
end T17.Maps.Layers
