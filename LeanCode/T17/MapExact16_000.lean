import T17.MapSection16_000
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_0_0 : leaf16_0_0.compact = true := by decide +kernel
theorem rootleaf16_0_0 : leaf16_0_0.inRoots := high_row leaf16_0_0 high0 0 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_0_1 : leaf16_0_1.compact = true := by decide +kernel
theorem rootleaf16_0_1 : leaf16_0_1.inRoots := high_row leaf16_0_1 high0 0 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_0_2 : leaf16_0_2.compact = true := by decide +kernel
theorem rootleaf16_0_2 : leaf16_0_2.inRoots := high_row leaf16_0_2 high0 0 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_0_3 : leaf16_0_3.compact = true := by decide +kernel
theorem rootleaf16_0_3 : leaf16_0_3.inRoots := high_row leaf16_0_3 high0 0 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_0_4 : leaf16_0_4.compact = true := by decide +kernel
theorem rootleaf16_0_4 : leaf16_0_4.inRoots := high_row leaf16_0_4 high0 0 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_0_5 : leaf16_0_5.compact = true := by decide +kernel
theorem rootleaf16_0_5 : leaf16_0_5.inRoots := high_row leaf16_0_5 high0 0 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_0_6 : leaf16_0_6.compact = true := by decide +kernel
theorem rootleaf16_0_6 : leaf16_0_6.inRoots := high_row leaf16_0_6 high0 0 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_0_7 : leaf16_0_7.compact = true := by decide +kernel
theorem rootleaf16_0_7 : leaf16_0_7.inRoots := high_row leaf16_0_7 high0 0 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_0_8 : leaf16_0_8.compact = true := by decide +kernel
theorem rootleaf16_0_8 : leaf16_0_8.inRoots := high_row leaf16_0_8 high0 0 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_0_9 : leaf16_0_9.compact = true := by decide +kernel
theorem rootleaf16_0_9 : leaf16_0_9.inRoots := high_row leaf16_0_9 high0 0 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_0_10 : leaf16_0_10.compact = true := by decide +kernel
theorem rootleaf16_0_10 : leaf16_0_10.inRoots := high_row leaf16_0_10 high0 0 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_0_11 : leaf16_0_11.compact = true := by decide +kernel
theorem rootleaf16_0_11 : leaf16_0_11.inRoots := high_row leaf16_0_11 high0 0 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_0_12 : leaf16_0_12.compact = true := by decide +kernel
theorem rootleaf16_0_12 : leaf16_0_12.inRoots := high_row leaf16_0_12 high0 0 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_0_13 : leaf16_0_13.compact = true := by decide +kernel
theorem rootleaf16_0_13 : leaf16_0_13.inRoots := high_row leaf16_0_13 high0 0 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_0_14 : leaf16_0_14.compact = true := by decide +kernel
theorem rootleaf16_0_14 : leaf16_0_14.inRoots := high_row leaf16_0_14 high0 0 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_0_15 : leaf16_0_15.compact = true := by decide +kernel
theorem rootleaf16_0_15 : leaf16_0_15.inRoots := high_row leaf16_0_15 high0 0 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_0 : tier16_0.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_0_0,coverleaf16_0_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_0_2,coverleaf16_0_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_0_4,coverleaf16_0_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_0_6,coverleaf16_0_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_0_8,coverleaf16_0_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_0_10,coverleaf16_0_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_0_12,coverleaf16_0_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_0_14,coverleaf16_0_15⟩)⟩)⟩)⟩)
theorem rooted16_0 : tier16_0.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_0_0 rootleaf16_0_1) (Bank.branchRoots rootleaf16_0_2 rootleaf16_0_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_0_4 rootleaf16_0_5) (Bank.branchRoots rootleaf16_0_6 rootleaf16_0_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_0_8 rootleaf16_0_9) (Bank.branchRoots rootleaf16_0_10 rootleaf16_0_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_0_12 rootleaf16_0_13) (Bank.branchRoots rootleaf16_0_14 rootleaf16_0_15))))
end T17.Maps.Layers
