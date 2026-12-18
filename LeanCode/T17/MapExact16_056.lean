import T17.MapSection16_056
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_56_0 : leaf16_56_0.compact = true := by decide +kernel
theorem rootleaf16_56_0 : leaf16_56_0.inRoots := high_row leaf16_56_0 high56 56 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_56_1 : leaf16_56_1.compact = true := by decide +kernel
theorem rootleaf16_56_1 : leaf16_56_1.inRoots := high_row leaf16_56_1 high56 56 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_56_2 : leaf16_56_2.compact = true := by decide +kernel
theorem rootleaf16_56_2 : leaf16_56_2.inRoots := high_row leaf16_56_2 high56 56 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_56_3 : leaf16_56_3.compact = true := by decide +kernel
theorem rootleaf16_56_3 : leaf16_56_3.inRoots := high_row leaf16_56_3 high56 56 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_56_4 : leaf16_56_4.compact = true := by decide +kernel
theorem rootleaf16_56_4 : leaf16_56_4.inRoots := high_row leaf16_56_4 high56 56 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_56_5 : leaf16_56_5.compact = true := by decide +kernel
theorem rootleaf16_56_5 : leaf16_56_5.inRoots := high_row leaf16_56_5 high56 56 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_56_6 : leaf16_56_6.compact = true := by decide +kernel
theorem rootleaf16_56_6 : leaf16_56_6.inRoots := high_row leaf16_56_6 high56 56 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_56_7 : leaf16_56_7.compact = true := by decide +kernel
theorem rootleaf16_56_7 : leaf16_56_7.inRoots := high_row leaf16_56_7 high56 56 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_56_8 : leaf16_56_8.compact = true := by decide +kernel
theorem rootleaf16_56_8 : leaf16_56_8.inRoots := high_row leaf16_56_8 high56 56 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_56_9 : leaf16_56_9.compact = true := by decide +kernel
theorem rootleaf16_56_9 : leaf16_56_9.inRoots := high_row leaf16_56_9 high56 56 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_56_10 : leaf16_56_10.compact = true := by decide +kernel
theorem rootleaf16_56_10 : leaf16_56_10.inRoots := high_row leaf16_56_10 high56 56 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_56_11 : leaf16_56_11.compact = true := by decide +kernel
theorem rootleaf16_56_11 : leaf16_56_11.inRoots := high_row leaf16_56_11 high56 56 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_56_12 : leaf16_56_12.compact = true := by decide +kernel
theorem rootleaf16_56_12 : leaf16_56_12.inRoots := high_row leaf16_56_12 high56 56 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_56_13 : leaf16_56_13.compact = true := by decide +kernel
theorem rootleaf16_56_13 : leaf16_56_13.inRoots := high_row leaf16_56_13 high56 56 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_56_14 : leaf16_56_14.compact = true := by decide +kernel
theorem rootleaf16_56_14 : leaf16_56_14.inRoots := high_row leaf16_56_14 high56 56 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_56_15 : leaf16_56_15.compact = true := by decide +kernel
theorem rootleaf16_56_15 : leaf16_56_15.inRoots := high_row leaf16_56_15 high56 56 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_56 : tier16_56.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_56_0,coverleaf16_56_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_56_2,coverleaf16_56_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_56_4,coverleaf16_56_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_56_6,coverleaf16_56_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_56_8,coverleaf16_56_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_56_10,coverleaf16_56_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_56_12,coverleaf16_56_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_56_14,coverleaf16_56_15⟩)⟩)⟩)⟩)
theorem rooted16_56 : tier16_56.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_56_0 rootleaf16_56_1) (Bank.branchRoots rootleaf16_56_2 rootleaf16_56_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_56_4 rootleaf16_56_5) (Bank.branchRoots rootleaf16_56_6 rootleaf16_56_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_56_8 rootleaf16_56_9) (Bank.branchRoots rootleaf16_56_10 rootleaf16_56_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_56_12 rootleaf16_56_13) (Bank.branchRoots rootleaf16_56_14 rootleaf16_56_15))))
end T17.Maps.Layers
