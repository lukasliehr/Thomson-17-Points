import T17.MapSection16_040
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_40_0 : leaf16_40_0.compact = true := by decide +kernel
theorem rootleaf16_40_0 : leaf16_40_0.inRoots := high_row leaf16_40_0 high40 40 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_40_1 : leaf16_40_1.compact = true := by decide +kernel
theorem rootleaf16_40_1 : leaf16_40_1.inRoots := high_row leaf16_40_1 high40 40 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_40_2 : leaf16_40_2.compact = true := by decide +kernel
theorem rootleaf16_40_2 : leaf16_40_2.inRoots := high_row leaf16_40_2 high40 40 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_40_3 : leaf16_40_3.compact = true := by decide +kernel
theorem rootleaf16_40_3 : leaf16_40_3.inRoots := high_row leaf16_40_3 high40 40 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_40_4 : leaf16_40_4.compact = true := by decide +kernel
theorem rootleaf16_40_4 : leaf16_40_4.inRoots := high_row leaf16_40_4 high40 40 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_40_5 : leaf16_40_5.compact = true := by decide +kernel
theorem rootleaf16_40_5 : leaf16_40_5.inRoots := high_row leaf16_40_5 high40 40 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_40_6 : leaf16_40_6.compact = true := by decide +kernel
theorem rootleaf16_40_6 : leaf16_40_6.inRoots := high_row leaf16_40_6 high40 40 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_40_7 : leaf16_40_7.compact = true := by decide +kernel
theorem rootleaf16_40_7 : leaf16_40_7.inRoots := high_row leaf16_40_7 high40 40 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_40_8 : leaf16_40_8.compact = true := by decide +kernel
theorem rootleaf16_40_8 : leaf16_40_8.inRoots := high_row leaf16_40_8 high40 40 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_40_9 : leaf16_40_9.compact = true := by decide +kernel
theorem rootleaf16_40_9 : leaf16_40_9.inRoots := high_row leaf16_40_9 high40 40 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_40_10 : leaf16_40_10.compact = true := by decide +kernel
theorem rootleaf16_40_10 : leaf16_40_10.inRoots := high_row leaf16_40_10 high40 40 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_40_11 : leaf16_40_11.compact = true := by decide +kernel
theorem rootleaf16_40_11 : leaf16_40_11.inRoots := high_row leaf16_40_11 high40 40 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_40_12 : leaf16_40_12.compact = true := by decide +kernel
theorem rootleaf16_40_12 : leaf16_40_12.inRoots := high_row leaf16_40_12 high40 40 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_40_13 : leaf16_40_13.compact = true := by decide +kernel
theorem rootleaf16_40_13 : leaf16_40_13.inRoots := high_row leaf16_40_13 high40 40 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_40_14 : leaf16_40_14.compact = true := by decide +kernel
theorem rootleaf16_40_14 : leaf16_40_14.inRoots := high_row leaf16_40_14 high40 40 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_40_15 : leaf16_40_15.compact = true := by decide +kernel
theorem rootleaf16_40_15 : leaf16_40_15.inRoots := high_row leaf16_40_15 high40 40 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_40 : tier16_40.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_40_0,coverleaf16_40_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_40_2,coverleaf16_40_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_40_4,coverleaf16_40_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_40_6,coverleaf16_40_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_40_8,coverleaf16_40_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_40_10,coverleaf16_40_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_40_12,coverleaf16_40_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_40_14,coverleaf16_40_15⟩)⟩)⟩)⟩)
theorem rooted16_40 : tier16_40.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_40_0 rootleaf16_40_1) (Bank.branchRoots rootleaf16_40_2 rootleaf16_40_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_40_4 rootleaf16_40_5) (Bank.branchRoots rootleaf16_40_6 rootleaf16_40_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_40_8 rootleaf16_40_9) (Bank.branchRoots rootleaf16_40_10 rootleaf16_40_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_40_12 rootleaf16_40_13) (Bank.branchRoots rootleaf16_40_14 rootleaf16_40_15))))
end T17.Maps.Layers
