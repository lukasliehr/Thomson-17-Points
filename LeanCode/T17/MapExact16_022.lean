import T17.MapSection16_022
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_22_0 : leaf16_22_0.compact = true := by decide +kernel
theorem rootleaf16_22_0 : leaf16_22_0.inRoots := high_row leaf16_22_0 high22 22 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_22_1 : leaf16_22_1.compact = true := by decide +kernel
theorem rootleaf16_22_1 : leaf16_22_1.inRoots := high_row leaf16_22_1 high22 22 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_22_2 : leaf16_22_2.compact = true := by decide +kernel
theorem rootleaf16_22_2 : leaf16_22_2.inRoots := high_row leaf16_22_2 high22 22 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_22_3 : leaf16_22_3.compact = true := by decide +kernel
theorem rootleaf16_22_3 : leaf16_22_3.inRoots := high_row leaf16_22_3 high22 22 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_22_4 : leaf16_22_4.compact = true := by decide +kernel
theorem rootleaf16_22_4 : leaf16_22_4.inRoots := high_row leaf16_22_4 high22 22 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_22_5 : leaf16_22_5.compact = true := by decide +kernel
theorem rootleaf16_22_5 : leaf16_22_5.inRoots := high_row leaf16_22_5 high22 22 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_22_6 : leaf16_22_6.compact = true := by decide +kernel
theorem rootleaf16_22_6 : leaf16_22_6.inRoots := high_row leaf16_22_6 high22 22 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_22_7 : leaf16_22_7.compact = true := by decide +kernel
theorem rootleaf16_22_7 : leaf16_22_7.inRoots := high_row leaf16_22_7 high22 22 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_22_8 : leaf16_22_8.compact = true := by decide +kernel
theorem rootleaf16_22_8 : leaf16_22_8.inRoots := high_row leaf16_22_8 high22 22 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_22_9 : leaf16_22_9.compact = true := by decide +kernel
theorem rootleaf16_22_9 : leaf16_22_9.inRoots := high_row leaf16_22_9 high22 22 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_22_10 : leaf16_22_10.compact = true := by decide +kernel
theorem rootleaf16_22_10 : leaf16_22_10.inRoots := high_row leaf16_22_10 high22 22 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_22_11 : leaf16_22_11.compact = true := by decide +kernel
theorem rootleaf16_22_11 : leaf16_22_11.inRoots := high_row leaf16_22_11 high22 22 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_22_12 : leaf16_22_12.compact = true := by decide +kernel
theorem rootleaf16_22_12 : leaf16_22_12.inRoots := high_row leaf16_22_12 high22 22 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_22_13 : leaf16_22_13.compact = true := by decide +kernel
theorem rootleaf16_22_13 : leaf16_22_13.inRoots := high_row leaf16_22_13 high22 22 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_22_14 : leaf16_22_14.compact = true := by decide +kernel
theorem rootleaf16_22_14 : leaf16_22_14.inRoots := high_row leaf16_22_14 high22 22 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_22_15 : leaf16_22_15.compact = true := by decide +kernel
theorem rootleaf16_22_15 : leaf16_22_15.inRoots := high_row leaf16_22_15 high22 22 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_22 : tier16_22.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_22_0,coverleaf16_22_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_22_2,coverleaf16_22_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_22_4,coverleaf16_22_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_22_6,coverleaf16_22_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_22_8,coverleaf16_22_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_22_10,coverleaf16_22_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_22_12,coverleaf16_22_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_22_14,coverleaf16_22_15⟩)⟩)⟩)⟩)
theorem rooted16_22 : tier16_22.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_22_0 rootleaf16_22_1) (Bank.branchRoots rootleaf16_22_2 rootleaf16_22_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_22_4 rootleaf16_22_5) (Bank.branchRoots rootleaf16_22_6 rootleaf16_22_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_22_8 rootleaf16_22_9) (Bank.branchRoots rootleaf16_22_10 rootleaf16_22_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_22_12 rootleaf16_22_13) (Bank.branchRoots rootleaf16_22_14 rootleaf16_22_15))))
end T17.Maps.Layers
