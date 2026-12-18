import T17.MapSection16_028
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_28_0 : leaf16_28_0.compact = true := by decide +kernel
theorem rootleaf16_28_0 : leaf16_28_0.inRoots := high_row leaf16_28_0 high28 28 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_28_1 : leaf16_28_1.compact = true := by decide +kernel
theorem rootleaf16_28_1 : leaf16_28_1.inRoots := high_row leaf16_28_1 high28 28 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_28_2 : leaf16_28_2.compact = true := by decide +kernel
theorem rootleaf16_28_2 : leaf16_28_2.inRoots := high_row leaf16_28_2 high28 28 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_28_3 : leaf16_28_3.compact = true := by decide +kernel
theorem rootleaf16_28_3 : leaf16_28_3.inRoots := high_row leaf16_28_3 high28 28 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_28_4 : leaf16_28_4.compact = true := by decide +kernel
theorem rootleaf16_28_4 : leaf16_28_4.inRoots := high_row leaf16_28_4 high28 28 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_28_5 : leaf16_28_5.compact = true := by decide +kernel
theorem rootleaf16_28_5 : leaf16_28_5.inRoots := high_row leaf16_28_5 high28 28 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_28_6 : leaf16_28_6.compact = true := by decide +kernel
theorem rootleaf16_28_6 : leaf16_28_6.inRoots := high_row leaf16_28_6 high28 28 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_28_7 : leaf16_28_7.compact = true := by decide +kernel
theorem rootleaf16_28_7 : leaf16_28_7.inRoots := high_row leaf16_28_7 high28 28 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_28_8 : leaf16_28_8.compact = true := by decide +kernel
theorem rootleaf16_28_8 : leaf16_28_8.inRoots := high_row leaf16_28_8 high28 28 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_28_9 : leaf16_28_9.compact = true := by decide +kernel
theorem rootleaf16_28_9 : leaf16_28_9.inRoots := high_row leaf16_28_9 high28 28 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_28_10 : leaf16_28_10.compact = true := by decide +kernel
theorem rootleaf16_28_10 : leaf16_28_10.inRoots := high_row leaf16_28_10 high28 28 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_28_11 : leaf16_28_11.compact = true := by decide +kernel
theorem rootleaf16_28_11 : leaf16_28_11.inRoots := high_row leaf16_28_11 high28 28 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_28_12 : leaf16_28_12.compact = true := by decide +kernel
theorem rootleaf16_28_12 : leaf16_28_12.inRoots := high_row leaf16_28_12 high28 28 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_28_13 : leaf16_28_13.compact = true := by decide +kernel
theorem rootleaf16_28_13 : leaf16_28_13.inRoots := high_row leaf16_28_13 high28 28 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_28_14 : leaf16_28_14.compact = true := by decide +kernel
theorem rootleaf16_28_14 : leaf16_28_14.inRoots := high_row leaf16_28_14 high28 28 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_28_15 : leaf16_28_15.compact = true := by decide +kernel
theorem rootleaf16_28_15 : leaf16_28_15.inRoots := high_row leaf16_28_15 high28 28 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_28 : tier16_28.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_28_0,coverleaf16_28_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_28_2,coverleaf16_28_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_28_4,coverleaf16_28_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_28_6,coverleaf16_28_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_28_8,coverleaf16_28_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_28_10,coverleaf16_28_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_28_12,coverleaf16_28_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_28_14,coverleaf16_28_15⟩)⟩)⟩)⟩)
theorem rooted16_28 : tier16_28.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_28_0 rootleaf16_28_1) (Bank.branchRoots rootleaf16_28_2 rootleaf16_28_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_28_4 rootleaf16_28_5) (Bank.branchRoots rootleaf16_28_6 rootleaf16_28_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_28_8 rootleaf16_28_9) (Bank.branchRoots rootleaf16_28_10 rootleaf16_28_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_28_12 rootleaf16_28_13) (Bank.branchRoots rootleaf16_28_14 rootleaf16_28_15))))
end T17.Maps.Layers
