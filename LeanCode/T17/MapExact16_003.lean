import T17.MapSection16_003
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_3_0 : leaf16_3_0.compact = true := by decide +kernel
theorem rootleaf16_3_0 : leaf16_3_0.inRoots := high_row leaf16_3_0 high3 3 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_3_1 : leaf16_3_1.compact = true := by decide +kernel
theorem rootleaf16_3_1 : leaf16_3_1.inRoots := high_row leaf16_3_1 high3 3 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_3_2 : leaf16_3_2.compact = true := by decide +kernel
theorem rootleaf16_3_2 : leaf16_3_2.inRoots := high_row leaf16_3_2 high3 3 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_3_3 : leaf16_3_3.compact = true := by decide +kernel
theorem rootleaf16_3_3 : leaf16_3_3.inRoots := high_row leaf16_3_3 high3 3 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_3_4 : leaf16_3_4.compact = true := by decide +kernel
theorem rootleaf16_3_4 : leaf16_3_4.inRoots := high_row leaf16_3_4 high3 3 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_3_5 : leaf16_3_5.compact = true := by decide +kernel
theorem rootleaf16_3_5 : leaf16_3_5.inRoots := high_row leaf16_3_5 high3 3 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_3_6 : leaf16_3_6.compact = true := by decide +kernel
theorem rootleaf16_3_6 : leaf16_3_6.inRoots := high_row leaf16_3_6 high3 3 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_3_7 : leaf16_3_7.compact = true := by decide +kernel
theorem rootleaf16_3_7 : leaf16_3_7.inRoots := high_row leaf16_3_7 high3 3 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_3_8 : leaf16_3_8.compact = true := by decide +kernel
theorem rootleaf16_3_8 : leaf16_3_8.inRoots := high_row leaf16_3_8 high3 3 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_3_9 : leaf16_3_9.compact = true := by decide +kernel
theorem rootleaf16_3_9 : leaf16_3_9.inRoots := high_row leaf16_3_9 high3 3 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_3_10 : leaf16_3_10.compact = true := by decide +kernel
theorem rootleaf16_3_10 : leaf16_3_10.inRoots := high_row leaf16_3_10 high3 3 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_3_11 : leaf16_3_11.compact = true := by decide +kernel
theorem rootleaf16_3_11 : leaf16_3_11.inRoots := high_row leaf16_3_11 high3 3 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_3_12 : leaf16_3_12.compact = true := by decide +kernel
theorem rootleaf16_3_12 : leaf16_3_12.inRoots := high_row leaf16_3_12 high3 3 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_3_13 : leaf16_3_13.compact = true := by decide +kernel
theorem rootleaf16_3_13 : leaf16_3_13.inRoots := high_row leaf16_3_13 high3 3 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_3_14 : leaf16_3_14.compact = true := by decide +kernel
theorem rootleaf16_3_14 : leaf16_3_14.inRoots := high_row leaf16_3_14 high3 3 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_3_15 : leaf16_3_15.compact = true := by decide +kernel
theorem rootleaf16_3_15 : leaf16_3_15.inRoots := high_row leaf16_3_15 high3 3 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_3 : tier16_3.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_3_0,coverleaf16_3_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_3_2,coverleaf16_3_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_3_4,coverleaf16_3_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_3_6,coverleaf16_3_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_3_8,coverleaf16_3_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_3_10,coverleaf16_3_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_3_12,coverleaf16_3_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_3_14,coverleaf16_3_15⟩)⟩)⟩)⟩)
theorem rooted16_3 : tier16_3.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_3_0 rootleaf16_3_1) (Bank.branchRoots rootleaf16_3_2 rootleaf16_3_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_3_4 rootleaf16_3_5) (Bank.branchRoots rootleaf16_3_6 rootleaf16_3_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_3_8 rootleaf16_3_9) (Bank.branchRoots rootleaf16_3_10 rootleaf16_3_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_3_12 rootleaf16_3_13) (Bank.branchRoots rootleaf16_3_14 rootleaf16_3_15))))
end T17.Maps.Layers
