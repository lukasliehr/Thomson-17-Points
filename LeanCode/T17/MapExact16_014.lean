import T17.MapSection16_014
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_14_0 : leaf16_14_0.compact = true := by decide +kernel
theorem rootleaf16_14_0 : leaf16_14_0.inRoots := high_row leaf16_14_0 high14 14 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_14_1 : leaf16_14_1.compact = true := by decide +kernel
theorem rootleaf16_14_1 : leaf16_14_1.inRoots := high_row leaf16_14_1 high14 14 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_14_2 : leaf16_14_2.compact = true := by decide +kernel
theorem rootleaf16_14_2 : leaf16_14_2.inRoots := high_row leaf16_14_2 high14 14 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_14_3 : leaf16_14_3.compact = true := by decide +kernel
theorem rootleaf16_14_3 : leaf16_14_3.inRoots := high_row leaf16_14_3 high14 14 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_14_4 : leaf16_14_4.compact = true := by decide +kernel
theorem rootleaf16_14_4 : leaf16_14_4.inRoots := high_row leaf16_14_4 high14 14 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_14_5 : leaf16_14_5.compact = true := by decide +kernel
theorem rootleaf16_14_5 : leaf16_14_5.inRoots := high_row leaf16_14_5 high14 14 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_14_6 : leaf16_14_6.compact = true := by decide +kernel
theorem rootleaf16_14_6 : leaf16_14_6.inRoots := high_row leaf16_14_6 high14 14 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_14_7 : leaf16_14_7.compact = true := by decide +kernel
theorem rootleaf16_14_7 : leaf16_14_7.inRoots := high_row leaf16_14_7 high14 14 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_14_8 : leaf16_14_8.compact = true := by decide +kernel
theorem rootleaf16_14_8 : leaf16_14_8.inRoots := high_row leaf16_14_8 high14 14 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_14_9 : leaf16_14_9.compact = true := by decide +kernel
theorem rootleaf16_14_9 : leaf16_14_9.inRoots := high_row leaf16_14_9 high14 14 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_14_10 : leaf16_14_10.compact = true := by decide +kernel
theorem rootleaf16_14_10 : leaf16_14_10.inRoots := high_row leaf16_14_10 high14 14 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_14_11 : leaf16_14_11.compact = true := by decide +kernel
theorem rootleaf16_14_11 : leaf16_14_11.inRoots := high_row leaf16_14_11 high14 14 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_14_12 : leaf16_14_12.compact = true := by decide +kernel
theorem rootleaf16_14_12 : leaf16_14_12.inRoots := high_row leaf16_14_12 high14 14 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_14_13 : leaf16_14_13.compact = true := by decide +kernel
theorem rootleaf16_14_13 : leaf16_14_13.inRoots := high_row leaf16_14_13 high14 14 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_14_14 : leaf16_14_14.compact = true := by decide +kernel
theorem rootleaf16_14_14 : leaf16_14_14.inRoots := high_row leaf16_14_14 high14 14 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_14_15 : leaf16_14_15.compact = true := by decide +kernel
theorem rootleaf16_14_15 : leaf16_14_15.inRoots := high_row leaf16_14_15 high14 14 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_14 : tier16_14.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_14_0,coverleaf16_14_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_14_2,coverleaf16_14_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_14_4,coverleaf16_14_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_14_6,coverleaf16_14_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_14_8,coverleaf16_14_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_14_10,coverleaf16_14_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_14_12,coverleaf16_14_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_14_14,coverleaf16_14_15⟩)⟩)⟩)⟩)
theorem rooted16_14 : tier16_14.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_14_0 rootleaf16_14_1) (Bank.branchRoots rootleaf16_14_2 rootleaf16_14_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_14_4 rootleaf16_14_5) (Bank.branchRoots rootleaf16_14_6 rootleaf16_14_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_14_8 rootleaf16_14_9) (Bank.branchRoots rootleaf16_14_10 rootleaf16_14_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_14_12 rootleaf16_14_13) (Bank.branchRoots rootleaf16_14_14 rootleaf16_14_15))))
end T17.Maps.Layers
