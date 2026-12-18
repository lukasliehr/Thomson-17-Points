import T17.MapSection16_025
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_25_0 : leaf16_25_0.compact = true := by decide +kernel
theorem rootleaf16_25_0 : leaf16_25_0.inRoots := high_row leaf16_25_0 high25 25 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_25_1 : leaf16_25_1.compact = true := by decide +kernel
theorem rootleaf16_25_1 : leaf16_25_1.inRoots := high_row leaf16_25_1 high25 25 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_25_2 : leaf16_25_2.compact = true := by decide +kernel
theorem rootleaf16_25_2 : leaf16_25_2.inRoots := high_row leaf16_25_2 high25 25 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_25_3 : leaf16_25_3.compact = true := by decide +kernel
theorem rootleaf16_25_3 : leaf16_25_3.inRoots := high_row leaf16_25_3 high25 25 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_25_4 : leaf16_25_4.compact = true := by decide +kernel
theorem rootleaf16_25_4 : leaf16_25_4.inRoots := high_row leaf16_25_4 high25 25 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_25_5 : leaf16_25_5.compact = true := by decide +kernel
theorem rootleaf16_25_5 : leaf16_25_5.inRoots := high_row leaf16_25_5 high25 25 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_25_6 : leaf16_25_6.compact = true := by decide +kernel
theorem rootleaf16_25_6 : leaf16_25_6.inRoots := high_row leaf16_25_6 high25 25 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_25_7 : leaf16_25_7.compact = true := by decide +kernel
theorem rootleaf16_25_7 : leaf16_25_7.inRoots := high_row leaf16_25_7 high25 25 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_25_8 : leaf16_25_8.compact = true := by decide +kernel
theorem rootleaf16_25_8 : leaf16_25_8.inRoots := high_row leaf16_25_8 high25 25 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_25_9 : leaf16_25_9.compact = true := by decide +kernel
theorem rootleaf16_25_9 : leaf16_25_9.inRoots := high_row leaf16_25_9 high25 25 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_25_10 : leaf16_25_10.compact = true := by decide +kernel
theorem rootleaf16_25_10 : leaf16_25_10.inRoots := high_row leaf16_25_10 high25 25 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_25_11 : leaf16_25_11.compact = true := by decide +kernel
theorem rootleaf16_25_11 : leaf16_25_11.inRoots := high_row leaf16_25_11 high25 25 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_25_12 : leaf16_25_12.compact = true := by decide +kernel
theorem rootleaf16_25_12 : leaf16_25_12.inRoots := high_row leaf16_25_12 high25 25 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_25_13 : leaf16_25_13.compact = true := by decide +kernel
theorem rootleaf16_25_13 : leaf16_25_13.inRoots := high_row leaf16_25_13 high25 25 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_25_14 : leaf16_25_14.compact = true := by decide +kernel
theorem rootleaf16_25_14 : leaf16_25_14.inRoots := high_row leaf16_25_14 high25 25 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_25_15 : leaf16_25_15.compact = true := by decide +kernel
theorem rootleaf16_25_15 : leaf16_25_15.inRoots := high_row leaf16_25_15 high25 25 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_25 : tier16_25.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_25_0,coverleaf16_25_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_25_2,coverleaf16_25_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_25_4,coverleaf16_25_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_25_6,coverleaf16_25_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_25_8,coverleaf16_25_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_25_10,coverleaf16_25_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_25_12,coverleaf16_25_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_25_14,coverleaf16_25_15⟩)⟩)⟩)⟩)
theorem rooted16_25 : tier16_25.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_25_0 rootleaf16_25_1) (Bank.branchRoots rootleaf16_25_2 rootleaf16_25_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_25_4 rootleaf16_25_5) (Bank.branchRoots rootleaf16_25_6 rootleaf16_25_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_25_8 rootleaf16_25_9) (Bank.branchRoots rootleaf16_25_10 rootleaf16_25_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_25_12 rootleaf16_25_13) (Bank.branchRoots rootleaf16_25_14 rootleaf16_25_15))))
end T17.Maps.Layers
