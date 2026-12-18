import T17.MapSection16_021
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_21_0 : leaf16_21_0.compact = true := by decide +kernel
theorem rootleaf16_21_0 : leaf16_21_0.inRoots := high_row leaf16_21_0 high21 21 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_21_1 : leaf16_21_1.compact = true := by decide +kernel
theorem rootleaf16_21_1 : leaf16_21_1.inRoots := high_row leaf16_21_1 high21 21 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_21_2 : leaf16_21_2.compact = true := by decide +kernel
theorem rootleaf16_21_2 : leaf16_21_2.inRoots := high_row leaf16_21_2 high21 21 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_21_3 : leaf16_21_3.compact = true := by decide +kernel
theorem rootleaf16_21_3 : leaf16_21_3.inRoots := high_row leaf16_21_3 high21 21 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_21_4 : leaf16_21_4.compact = true := by decide +kernel
theorem rootleaf16_21_4 : leaf16_21_4.inRoots := high_row leaf16_21_4 high21 21 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_21_5 : leaf16_21_5.compact = true := by decide +kernel
theorem rootleaf16_21_5 : leaf16_21_5.inRoots := high_row leaf16_21_5 high21 21 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_21_6 : leaf16_21_6.compact = true := by decide +kernel
theorem rootleaf16_21_6 : leaf16_21_6.inRoots := high_row leaf16_21_6 high21 21 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_21_7 : leaf16_21_7.compact = true := by decide +kernel
theorem rootleaf16_21_7 : leaf16_21_7.inRoots := high_row leaf16_21_7 high21 21 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_21_8 : leaf16_21_8.compact = true := by decide +kernel
theorem rootleaf16_21_8 : leaf16_21_8.inRoots := high_row leaf16_21_8 high21 21 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_21_9 : leaf16_21_9.compact = true := by decide +kernel
theorem rootleaf16_21_9 : leaf16_21_9.inRoots := high_row leaf16_21_9 high21 21 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_21_10 : leaf16_21_10.compact = true := by decide +kernel
theorem rootleaf16_21_10 : leaf16_21_10.inRoots := high_row leaf16_21_10 high21 21 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_21_11 : leaf16_21_11.compact = true := by decide +kernel
theorem rootleaf16_21_11 : leaf16_21_11.inRoots := high_row leaf16_21_11 high21 21 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_21_12 : leaf16_21_12.compact = true := by decide +kernel
theorem rootleaf16_21_12 : leaf16_21_12.inRoots := high_row leaf16_21_12 high21 21 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_21_13 : leaf16_21_13.compact = true := by decide +kernel
theorem rootleaf16_21_13 : leaf16_21_13.inRoots := high_row leaf16_21_13 high21 21 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_21_14 : leaf16_21_14.compact = true := by decide +kernel
theorem rootleaf16_21_14 : leaf16_21_14.inRoots := high_row leaf16_21_14 high21 21 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_21_15 : leaf16_21_15.compact = true := by decide +kernel
theorem rootleaf16_21_15 : leaf16_21_15.inRoots := high_row leaf16_21_15 high21 21 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_21 : tier16_21.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_21_0,coverleaf16_21_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_21_2,coverleaf16_21_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_21_4,coverleaf16_21_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_21_6,coverleaf16_21_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_21_8,coverleaf16_21_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_21_10,coverleaf16_21_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_21_12,coverleaf16_21_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_21_14,coverleaf16_21_15⟩)⟩)⟩)⟩)
theorem rooted16_21 : tier16_21.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_21_0 rootleaf16_21_1) (Bank.branchRoots rootleaf16_21_2 rootleaf16_21_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_21_4 rootleaf16_21_5) (Bank.branchRoots rootleaf16_21_6 rootleaf16_21_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_21_8 rootleaf16_21_9) (Bank.branchRoots rootleaf16_21_10 rootleaf16_21_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_21_12 rootleaf16_21_13) (Bank.branchRoots rootleaf16_21_14 rootleaf16_21_15))))
end T17.Maps.Layers
