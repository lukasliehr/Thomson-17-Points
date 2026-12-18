import T17.MapSection16_002
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_2_0 : leaf16_2_0.compact = true := by decide +kernel
theorem rootleaf16_2_0 : leaf16_2_0.inRoots := high_row leaf16_2_0 high2 2 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_2_1 : leaf16_2_1.compact = true := by decide +kernel
theorem rootleaf16_2_1 : leaf16_2_1.inRoots := high_row leaf16_2_1 high2 2 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_2_2 : leaf16_2_2.compact = true := by decide +kernel
theorem rootleaf16_2_2 : leaf16_2_2.inRoots := high_row leaf16_2_2 high2 2 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_2_3 : leaf16_2_3.compact = true := by decide +kernel
theorem rootleaf16_2_3 : leaf16_2_3.inRoots := high_row leaf16_2_3 high2 2 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_2_4 : leaf16_2_4.compact = true := by decide +kernel
theorem rootleaf16_2_4 : leaf16_2_4.inRoots := high_row leaf16_2_4 high2 2 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_2_5 : leaf16_2_5.compact = true := by decide +kernel
theorem rootleaf16_2_5 : leaf16_2_5.inRoots := high_row leaf16_2_5 high2 2 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_2_6 : leaf16_2_6.compact = true := by decide +kernel
theorem rootleaf16_2_6 : leaf16_2_6.inRoots := high_row leaf16_2_6 high2 2 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_2_7 : leaf16_2_7.compact = true := by decide +kernel
theorem rootleaf16_2_7 : leaf16_2_7.inRoots := high_row leaf16_2_7 high2 2 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_2_8 : leaf16_2_8.compact = true := by decide +kernel
theorem rootleaf16_2_8 : leaf16_2_8.inRoots := high_row leaf16_2_8 high2 2 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_2_9 : leaf16_2_9.compact = true := by decide +kernel
theorem rootleaf16_2_9 : leaf16_2_9.inRoots := high_row leaf16_2_9 high2 2 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_2_10 : leaf16_2_10.compact = true := by decide +kernel
theorem rootleaf16_2_10 : leaf16_2_10.inRoots := high_row leaf16_2_10 high2 2 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_2_11 : leaf16_2_11.compact = true := by decide +kernel
theorem rootleaf16_2_11 : leaf16_2_11.inRoots := high_row leaf16_2_11 high2 2 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_2_12 : leaf16_2_12.compact = true := by decide +kernel
theorem rootleaf16_2_12 : leaf16_2_12.inRoots := high_row leaf16_2_12 high2 2 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_2_13 : leaf16_2_13.compact = true := by decide +kernel
theorem rootleaf16_2_13 : leaf16_2_13.inRoots := high_row leaf16_2_13 high2 2 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_2_14 : leaf16_2_14.compact = true := by decide +kernel
theorem rootleaf16_2_14 : leaf16_2_14.inRoots := high_row leaf16_2_14 high2 2 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_2_15 : leaf16_2_15.compact = true := by decide +kernel
theorem rootleaf16_2_15 : leaf16_2_15.inRoots := high_row leaf16_2_15 high2 2 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_2 : tier16_2.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_2_0,coverleaf16_2_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_2_2,coverleaf16_2_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_2_4,coverleaf16_2_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_2_6,coverleaf16_2_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_2_8,coverleaf16_2_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_2_10,coverleaf16_2_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_2_12,coverleaf16_2_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_2_14,coverleaf16_2_15⟩)⟩)⟩)⟩)
theorem rooted16_2 : tier16_2.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_2_0 rootleaf16_2_1) (Bank.branchRoots rootleaf16_2_2 rootleaf16_2_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_2_4 rootleaf16_2_5) (Bank.branchRoots rootleaf16_2_6 rootleaf16_2_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_2_8 rootleaf16_2_9) (Bank.branchRoots rootleaf16_2_10 rootleaf16_2_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_2_12 rootleaf16_2_13) (Bank.branchRoots rootleaf16_2_14 rootleaf16_2_15))))
end T17.Maps.Layers
