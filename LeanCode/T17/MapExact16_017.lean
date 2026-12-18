import T17.MapSection16_017
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_17_0 : leaf16_17_0.compact = true := by decide +kernel
theorem rootleaf16_17_0 : leaf16_17_0.inRoots := high_row leaf16_17_0 high17 17 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_17_1 : leaf16_17_1.compact = true := by decide +kernel
theorem rootleaf16_17_1 : leaf16_17_1.inRoots := high_row leaf16_17_1 high17 17 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_17_2 : leaf16_17_2.compact = true := by decide +kernel
theorem rootleaf16_17_2 : leaf16_17_2.inRoots := high_row leaf16_17_2 high17 17 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_17_3 : leaf16_17_3.compact = true := by decide +kernel
theorem rootleaf16_17_3 : leaf16_17_3.inRoots := high_row leaf16_17_3 high17 17 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_17_4 : leaf16_17_4.compact = true := by decide +kernel
theorem rootleaf16_17_4 : leaf16_17_4.inRoots := high_row leaf16_17_4 high17 17 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_17_5 : leaf16_17_5.compact = true := by decide +kernel
theorem rootleaf16_17_5 : leaf16_17_5.inRoots := high_row leaf16_17_5 high17 17 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_17_6 : leaf16_17_6.compact = true := by decide +kernel
theorem rootleaf16_17_6 : leaf16_17_6.inRoots := high_row leaf16_17_6 high17 17 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_17_7 : leaf16_17_7.compact = true := by decide +kernel
theorem rootleaf16_17_7 : leaf16_17_7.inRoots := high_row leaf16_17_7 high17 17 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_17_8 : leaf16_17_8.compact = true := by decide +kernel
theorem rootleaf16_17_8 : leaf16_17_8.inRoots := high_row leaf16_17_8 high17 17 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_17_9 : leaf16_17_9.compact = true := by decide +kernel
theorem rootleaf16_17_9 : leaf16_17_9.inRoots := high_row leaf16_17_9 high17 17 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_17_10 : leaf16_17_10.compact = true := by decide +kernel
theorem rootleaf16_17_10 : leaf16_17_10.inRoots := high_row leaf16_17_10 high17 17 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_17_11 : leaf16_17_11.compact = true := by decide +kernel
theorem rootleaf16_17_11 : leaf16_17_11.inRoots := high_row leaf16_17_11 high17 17 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_17_12 : leaf16_17_12.compact = true := by decide +kernel
theorem rootleaf16_17_12 : leaf16_17_12.inRoots := high_row leaf16_17_12 high17 17 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_17_13 : leaf16_17_13.compact = true := by decide +kernel
theorem rootleaf16_17_13 : leaf16_17_13.inRoots := high_row leaf16_17_13 high17 17 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_17_14 : leaf16_17_14.compact = true := by decide +kernel
theorem rootleaf16_17_14 : leaf16_17_14.inRoots := high_row leaf16_17_14 high17 17 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_17_15 : leaf16_17_15.compact = true := by decide +kernel
theorem rootleaf16_17_15 : leaf16_17_15.inRoots := high_row leaf16_17_15 high17 17 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_17 : tier16_17.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_17_0,coverleaf16_17_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_17_2,coverleaf16_17_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_17_4,coverleaf16_17_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_17_6,coverleaf16_17_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_17_8,coverleaf16_17_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_17_10,coverleaf16_17_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_17_12,coverleaf16_17_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_17_14,coverleaf16_17_15⟩)⟩)⟩)⟩)
theorem rooted16_17 : tier16_17.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_17_0 rootleaf16_17_1) (Bank.branchRoots rootleaf16_17_2 rootleaf16_17_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_17_4 rootleaf16_17_5) (Bank.branchRoots rootleaf16_17_6 rootleaf16_17_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_17_8 rootleaf16_17_9) (Bank.branchRoots rootleaf16_17_10 rootleaf16_17_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_17_12 rootleaf16_17_13) (Bank.branchRoots rootleaf16_17_14 rootleaf16_17_15))))
end T17.Maps.Layers
