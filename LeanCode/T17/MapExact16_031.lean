import T17.MapSection16_031
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_31_0 : leaf16_31_0.compact = true := by decide +kernel
theorem rootleaf16_31_0 : leaf16_31_0.inRoots := high_row leaf16_31_0 high31 31 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_31_1 : leaf16_31_1.compact = true := by decide +kernel
theorem rootleaf16_31_1 : leaf16_31_1.inRoots := high_row leaf16_31_1 high31 31 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_31_2 : leaf16_31_2.compact = true := by decide +kernel
theorem rootleaf16_31_2 : leaf16_31_2.inRoots := high_row leaf16_31_2 high31 31 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_31_3 : leaf16_31_3.compact = true := by decide +kernel
theorem rootleaf16_31_3 : leaf16_31_3.inRoots := high_row leaf16_31_3 high31 31 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_31_4 : leaf16_31_4.compact = true := by decide +kernel
theorem rootleaf16_31_4 : leaf16_31_4.inRoots := high_row leaf16_31_4 high31 31 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_31_5 : leaf16_31_5.compact = true := by decide +kernel
theorem rootleaf16_31_5 : leaf16_31_5.inRoots := high_row leaf16_31_5 high31 31 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_31_6 : leaf16_31_6.compact = true := by decide +kernel
theorem rootleaf16_31_6 : leaf16_31_6.inRoots := high_row leaf16_31_6 high31 31 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_31_7 : leaf16_31_7.compact = true := by decide +kernel
theorem rootleaf16_31_7 : leaf16_31_7.inRoots := high_row leaf16_31_7 high31 31 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_31_8 : leaf16_31_8.compact = true := by decide +kernel
theorem rootleaf16_31_8 : leaf16_31_8.inRoots := high_row leaf16_31_8 high31 31 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_31_9 : leaf16_31_9.compact = true := by decide +kernel
theorem rootleaf16_31_9 : leaf16_31_9.inRoots := high_row leaf16_31_9 high31 31 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_31_10 : leaf16_31_10.compact = true := by decide +kernel
theorem rootleaf16_31_10 : leaf16_31_10.inRoots := high_row leaf16_31_10 high31 31 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_31_11 : leaf16_31_11.compact = true := by decide +kernel
theorem rootleaf16_31_11 : leaf16_31_11.inRoots := high_row leaf16_31_11 high31 31 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_31_12 : leaf16_31_12.compact = true := by decide +kernel
theorem rootleaf16_31_12 : leaf16_31_12.inRoots := high_row leaf16_31_12 high31 31 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_31_13 : leaf16_31_13.compact = true := by decide +kernel
theorem rootleaf16_31_13 : leaf16_31_13.inRoots := high_row leaf16_31_13 high31 31 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_31_14 : leaf16_31_14.compact = true := by decide +kernel
theorem rootleaf16_31_14 : leaf16_31_14.inRoots := high_row leaf16_31_14 high31 31 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_31_15 : leaf16_31_15.compact = true := by decide +kernel
theorem rootleaf16_31_15 : leaf16_31_15.inRoots := high_row leaf16_31_15 high31 31 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_31 : tier16_31.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_31_0,coverleaf16_31_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_31_2,coverleaf16_31_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_31_4,coverleaf16_31_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_31_6,coverleaf16_31_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_31_8,coverleaf16_31_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_31_10,coverleaf16_31_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_31_12,coverleaf16_31_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_31_14,coverleaf16_31_15⟩)⟩)⟩)⟩)
theorem rooted16_31 : tier16_31.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_31_0 rootleaf16_31_1) (Bank.branchRoots rootleaf16_31_2 rootleaf16_31_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_31_4 rootleaf16_31_5) (Bank.branchRoots rootleaf16_31_6 rootleaf16_31_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_31_8 rootleaf16_31_9) (Bank.branchRoots rootleaf16_31_10 rootleaf16_31_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_31_12 rootleaf16_31_13) (Bank.branchRoots rootleaf16_31_14 rootleaf16_31_15))))
end T17.Maps.Layers
