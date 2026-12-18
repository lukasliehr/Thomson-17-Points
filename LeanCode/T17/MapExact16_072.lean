import T17.MapSection16_072
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_72_0 : leaf16_72_0.compact = true := by decide +kernel
theorem rootleaf16_72_0 : leaf16_72_0.inRoots := high_row leaf16_72_0 high72 72 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_72_1 : leaf16_72_1.compact = true := by decide +kernel
theorem rootleaf16_72_1 : leaf16_72_1.inRoots := high_row leaf16_72_1 high72 72 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_72_2 : leaf16_72_2.compact = true := by decide +kernel
theorem rootleaf16_72_2 : leaf16_72_2.inRoots := high_row leaf16_72_2 high72 72 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_72_3 : leaf16_72_3.compact = true := by decide +kernel
theorem rootleaf16_72_3 : leaf16_72_3.inRoots := high_row leaf16_72_3 high72 72 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_72_4 : leaf16_72_4.compact = true := by decide +kernel
theorem rootleaf16_72_4 : leaf16_72_4.inRoots := high_row leaf16_72_4 high72 72 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_72_5 : leaf16_72_5.compact = true := by decide +kernel
theorem rootleaf16_72_5 : leaf16_72_5.inRoots := high_row leaf16_72_5 high72 72 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_72_6 : leaf16_72_6.compact = true := by decide +kernel
theorem rootleaf16_72_6 : leaf16_72_6.inRoots := high_row leaf16_72_6 high72 72 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_72_7 : leaf16_72_7.compact = true := by decide +kernel
theorem rootleaf16_72_7 : leaf16_72_7.inRoots := high_row leaf16_72_7 high72 72 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_72_8 : leaf16_72_8.compact = true := by decide +kernel
theorem rootleaf16_72_8 : leaf16_72_8.inRoots := high_row leaf16_72_8 high72 72 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_72_9 : leaf16_72_9.compact = true := by decide +kernel
theorem rootleaf16_72_9 : leaf16_72_9.inRoots := high_row leaf16_72_9 high72 72 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_72_10 : leaf16_72_10.compact = true := by decide +kernel
theorem rootleaf16_72_10 : leaf16_72_10.inRoots := high_row leaf16_72_10 high72 72 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_72_11 : leaf16_72_11.compact = true := by decide +kernel
theorem rootleaf16_72_11 : leaf16_72_11.inRoots := high_row leaf16_72_11 high72 72 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_72_12 : leaf16_72_12.compact = true := by decide +kernel
theorem rootleaf16_72_12 : leaf16_72_12.inRoots := high_row leaf16_72_12 high72 72 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_72_13 : leaf16_72_13.compact = true := by decide +kernel
theorem rootleaf16_72_13 : leaf16_72_13.inRoots := high_row leaf16_72_13 high72 72 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_72_14 : leaf16_72_14.compact = true := by decide +kernel
theorem rootleaf16_72_14 : leaf16_72_14.inRoots := high_row leaf16_72_14 high72 72 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_72_15 : leaf16_72_15.compact = true := by decide +kernel
theorem rootleaf16_72_15 : leaf16_72_15.inRoots := high_row leaf16_72_15 high72 72 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_72 : tier16_72.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_72_0,coverleaf16_72_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_72_2,coverleaf16_72_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_72_4,coverleaf16_72_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_72_6,coverleaf16_72_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_72_8,coverleaf16_72_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_72_10,coverleaf16_72_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_72_12,coverleaf16_72_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_72_14,coverleaf16_72_15⟩)⟩)⟩)⟩)
theorem rooted16_72 : tier16_72.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_72_0 rootleaf16_72_1) (Bank.branchRoots rootleaf16_72_2 rootleaf16_72_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_72_4 rootleaf16_72_5) (Bank.branchRoots rootleaf16_72_6 rootleaf16_72_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_72_8 rootleaf16_72_9) (Bank.branchRoots rootleaf16_72_10 rootleaf16_72_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_72_12 rootleaf16_72_13) (Bank.branchRoots rootleaf16_72_14 rootleaf16_72_15))))
end T17.Maps.Layers
