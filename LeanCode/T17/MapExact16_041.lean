import T17.MapSection16_041
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_41_0 : leaf16_41_0.compact = true := by decide +kernel
theorem rootleaf16_41_0 : leaf16_41_0.inRoots := high_row leaf16_41_0 high41 41 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_41_1 : leaf16_41_1.compact = true := by decide +kernel
theorem rootleaf16_41_1 : leaf16_41_1.inRoots := high_row leaf16_41_1 high41 41 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_41_2 : leaf16_41_2.compact = true := by decide +kernel
theorem rootleaf16_41_2 : leaf16_41_2.inRoots := high_row leaf16_41_2 high41 41 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_41_3 : leaf16_41_3.compact = true := by decide +kernel
theorem rootleaf16_41_3 : leaf16_41_3.inRoots := high_row leaf16_41_3 high41 41 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_41_4 : leaf16_41_4.compact = true := by decide +kernel
theorem rootleaf16_41_4 : leaf16_41_4.inRoots := high_row leaf16_41_4 high41 41 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_41_5 : leaf16_41_5.compact = true := by decide +kernel
theorem rootleaf16_41_5 : leaf16_41_5.inRoots := high_row leaf16_41_5 high41 41 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_41_6 : leaf16_41_6.compact = true := by decide +kernel
theorem rootleaf16_41_6 : leaf16_41_6.inRoots := high_row leaf16_41_6 high41 41 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_41_7 : leaf16_41_7.compact = true := by decide +kernel
theorem rootleaf16_41_7 : leaf16_41_7.inRoots := high_row leaf16_41_7 high41 41 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_41_8 : leaf16_41_8.compact = true := by decide +kernel
theorem rootleaf16_41_8 : leaf16_41_8.inRoots := high_row leaf16_41_8 high41 41 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_41_9 : leaf16_41_9.compact = true := by decide +kernel
theorem rootleaf16_41_9 : leaf16_41_9.inRoots := high_row leaf16_41_9 high41 41 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_41_10 : leaf16_41_10.compact = true := by decide +kernel
theorem rootleaf16_41_10 : leaf16_41_10.inRoots := high_row leaf16_41_10 high41 41 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_41_11 : leaf16_41_11.compact = true := by decide +kernel
theorem rootleaf16_41_11 : leaf16_41_11.inRoots := high_row leaf16_41_11 high41 41 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_41_12 : leaf16_41_12.compact = true := by decide +kernel
theorem rootleaf16_41_12 : leaf16_41_12.inRoots := high_row leaf16_41_12 high41 41 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_41_13 : leaf16_41_13.compact = true := by decide +kernel
theorem rootleaf16_41_13 : leaf16_41_13.inRoots := high_row leaf16_41_13 high41 41 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_41_14 : leaf16_41_14.compact = true := by decide +kernel
theorem rootleaf16_41_14 : leaf16_41_14.inRoots := high_row leaf16_41_14 high41 41 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_41_15 : leaf16_41_15.compact = true := by decide +kernel
theorem rootleaf16_41_15 : leaf16_41_15.inRoots := high_row leaf16_41_15 high41 41 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_41 : tier16_41.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_41_0,coverleaf16_41_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_41_2,coverleaf16_41_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_41_4,coverleaf16_41_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_41_6,coverleaf16_41_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_41_8,coverleaf16_41_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_41_10,coverleaf16_41_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_41_12,coverleaf16_41_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_41_14,coverleaf16_41_15⟩)⟩)⟩)⟩)
theorem rooted16_41 : tier16_41.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_41_0 rootleaf16_41_1) (Bank.branchRoots rootleaf16_41_2 rootleaf16_41_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_41_4 rootleaf16_41_5) (Bank.branchRoots rootleaf16_41_6 rootleaf16_41_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_41_8 rootleaf16_41_9) (Bank.branchRoots rootleaf16_41_10 rootleaf16_41_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_41_12 rootleaf16_41_13) (Bank.branchRoots rootleaf16_41_14 rootleaf16_41_15))))
end T17.Maps.Layers
