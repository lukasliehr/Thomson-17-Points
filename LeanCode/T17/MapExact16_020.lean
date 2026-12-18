import T17.MapSection16_020
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_20_0 : leaf16_20_0.compact = true := by decide +kernel
theorem rootleaf16_20_0 : leaf16_20_0.inRoots := high_row leaf16_20_0 high20 20 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_20_1 : leaf16_20_1.compact = true := by decide +kernel
theorem rootleaf16_20_1 : leaf16_20_1.inRoots := high_row leaf16_20_1 high20 20 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_20_2 : leaf16_20_2.compact = true := by decide +kernel
theorem rootleaf16_20_2 : leaf16_20_2.inRoots := high_row leaf16_20_2 high20 20 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_20_3 : leaf16_20_3.compact = true := by decide +kernel
theorem rootleaf16_20_3 : leaf16_20_3.inRoots := high_row leaf16_20_3 high20 20 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_20_4 : leaf16_20_4.compact = true := by decide +kernel
theorem rootleaf16_20_4 : leaf16_20_4.inRoots := high_row leaf16_20_4 high20 20 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_20_5 : leaf16_20_5.compact = true := by decide +kernel
theorem rootleaf16_20_5 : leaf16_20_5.inRoots := high_row leaf16_20_5 high20 20 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_20_6 : leaf16_20_6.compact = true := by decide +kernel
theorem rootleaf16_20_6 : leaf16_20_6.inRoots := high_row leaf16_20_6 high20 20 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_20_7 : leaf16_20_7.compact = true := by decide +kernel
theorem rootleaf16_20_7 : leaf16_20_7.inRoots := high_row leaf16_20_7 high20 20 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_20_8 : leaf16_20_8.compact = true := by decide +kernel
theorem rootleaf16_20_8 : leaf16_20_8.inRoots := high_row leaf16_20_8 high20 20 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_20_9 : leaf16_20_9.compact = true := by decide +kernel
theorem rootleaf16_20_9 : leaf16_20_9.inRoots := high_row leaf16_20_9 high20 20 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_20_10 : leaf16_20_10.compact = true := by decide +kernel
theorem rootleaf16_20_10 : leaf16_20_10.inRoots := high_row leaf16_20_10 high20 20 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_20_11 : leaf16_20_11.compact = true := by decide +kernel
theorem rootleaf16_20_11 : leaf16_20_11.inRoots := high_row leaf16_20_11 high20 20 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_20_12 : leaf16_20_12.compact = true := by decide +kernel
theorem rootleaf16_20_12 : leaf16_20_12.inRoots := high_row leaf16_20_12 high20 20 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_20_13 : leaf16_20_13.compact = true := by decide +kernel
theorem rootleaf16_20_13 : leaf16_20_13.inRoots := high_row leaf16_20_13 high20 20 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_20_14 : leaf16_20_14.compact = true := by decide +kernel
theorem rootleaf16_20_14 : leaf16_20_14.inRoots := high_row leaf16_20_14 high20 20 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_20_15 : leaf16_20_15.compact = true := by decide +kernel
theorem rootleaf16_20_15 : leaf16_20_15.inRoots := high_row leaf16_20_15 high20 20 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_20 : tier16_20.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_20_0,coverleaf16_20_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_20_2,coverleaf16_20_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_20_4,coverleaf16_20_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_20_6,coverleaf16_20_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_20_8,coverleaf16_20_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_20_10,coverleaf16_20_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_20_12,coverleaf16_20_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_20_14,coverleaf16_20_15⟩)⟩)⟩)⟩)
theorem rooted16_20 : tier16_20.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_20_0 rootleaf16_20_1) (Bank.branchRoots rootleaf16_20_2 rootleaf16_20_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_20_4 rootleaf16_20_5) (Bank.branchRoots rootleaf16_20_6 rootleaf16_20_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_20_8 rootleaf16_20_9) (Bank.branchRoots rootleaf16_20_10 rootleaf16_20_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_20_12 rootleaf16_20_13) (Bank.branchRoots rootleaf16_20_14 rootleaf16_20_15))))
end T17.Maps.Layers
