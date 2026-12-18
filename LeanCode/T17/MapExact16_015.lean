import T17.MapSection16_015
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_15_0 : leaf16_15_0.compact = true := by decide +kernel
theorem rootleaf16_15_0 : leaf16_15_0.inRoots := high_row leaf16_15_0 high15 15 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_15_1 : leaf16_15_1.compact = true := by decide +kernel
theorem rootleaf16_15_1 : leaf16_15_1.inRoots := high_row leaf16_15_1 high15 15 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_15_2 : leaf16_15_2.compact = true := by decide +kernel
theorem rootleaf16_15_2 : leaf16_15_2.inRoots := high_row leaf16_15_2 high15 15 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_15_3 : leaf16_15_3.compact = true := by decide +kernel
theorem rootleaf16_15_3 : leaf16_15_3.inRoots := high_row leaf16_15_3 high15 15 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_15_4 : leaf16_15_4.compact = true := by decide +kernel
theorem rootleaf16_15_4 : leaf16_15_4.inRoots := high_row leaf16_15_4 high15 15 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_15_5 : leaf16_15_5.compact = true := by decide +kernel
theorem rootleaf16_15_5 : leaf16_15_5.inRoots := high_row leaf16_15_5 high15 15 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_15_6 : leaf16_15_6.compact = true := by decide +kernel
theorem rootleaf16_15_6 : leaf16_15_6.inRoots := high_row leaf16_15_6 high15 15 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_15_7 : leaf16_15_7.compact = true := by decide +kernel
theorem rootleaf16_15_7 : leaf16_15_7.inRoots := high_row leaf16_15_7 high15 15 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_15_8 : leaf16_15_8.compact = true := by decide +kernel
theorem rootleaf16_15_8 : leaf16_15_8.inRoots := high_row leaf16_15_8 high15 15 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_15_9 : leaf16_15_9.compact = true := by decide +kernel
theorem rootleaf16_15_9 : leaf16_15_9.inRoots := high_row leaf16_15_9 high15 15 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_15_10 : leaf16_15_10.compact = true := by decide +kernel
theorem rootleaf16_15_10 : leaf16_15_10.inRoots := high_row leaf16_15_10 high15 15 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_15_11 : leaf16_15_11.compact = true := by decide +kernel
theorem rootleaf16_15_11 : leaf16_15_11.inRoots := high_row leaf16_15_11 high15 15 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_15_12 : leaf16_15_12.compact = true := by decide +kernel
theorem rootleaf16_15_12 : leaf16_15_12.inRoots := high_row leaf16_15_12 high15 15 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_15_13 : leaf16_15_13.compact = true := by decide +kernel
theorem rootleaf16_15_13 : leaf16_15_13.inRoots := high_row leaf16_15_13 high15 15 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_15_14 : leaf16_15_14.compact = true := by decide +kernel
theorem rootleaf16_15_14 : leaf16_15_14.inRoots := high_row leaf16_15_14 high15 15 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_15_15 : leaf16_15_15.compact = true := by decide +kernel
theorem rootleaf16_15_15 : leaf16_15_15.inRoots := high_row leaf16_15_15 high15 15 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_15 : tier16_15.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_15_0,coverleaf16_15_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_15_2,coverleaf16_15_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_15_4,coverleaf16_15_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_15_6,coverleaf16_15_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_15_8,coverleaf16_15_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_15_10,coverleaf16_15_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_15_12,coverleaf16_15_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_15_14,coverleaf16_15_15⟩)⟩)⟩)⟩)
theorem rooted16_15 : tier16_15.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_15_0 rootleaf16_15_1) (Bank.branchRoots rootleaf16_15_2 rootleaf16_15_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_15_4 rootleaf16_15_5) (Bank.branchRoots rootleaf16_15_6 rootleaf16_15_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_15_8 rootleaf16_15_9) (Bank.branchRoots rootleaf16_15_10 rootleaf16_15_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_15_12 rootleaf16_15_13) (Bank.branchRoots rootleaf16_15_14 rootleaf16_15_15))))
end T17.Maps.Layers
