import T17.MapSection16_036
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_36_0 : leaf16_36_0.compact = true := by decide +kernel
theorem rootleaf16_36_0 : leaf16_36_0.inRoots := high_row leaf16_36_0 high36 36 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_36_1 : leaf16_36_1.compact = true := by decide +kernel
theorem rootleaf16_36_1 : leaf16_36_1.inRoots := high_row leaf16_36_1 high36 36 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_36_2 : leaf16_36_2.compact = true := by decide +kernel
theorem rootleaf16_36_2 : leaf16_36_2.inRoots := high_row leaf16_36_2 high36 36 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_36_3 : leaf16_36_3.compact = true := by decide +kernel
theorem rootleaf16_36_3 : leaf16_36_3.inRoots := high_row leaf16_36_3 high36 36 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_36_4 : leaf16_36_4.compact = true := by decide +kernel
theorem rootleaf16_36_4 : leaf16_36_4.inRoots := high_row leaf16_36_4 high36 36 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_36_5 : leaf16_36_5.compact = true := by decide +kernel
theorem rootleaf16_36_5 : leaf16_36_5.inRoots := high_row leaf16_36_5 high36 36 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_36_6 : leaf16_36_6.compact = true := by decide +kernel
theorem rootleaf16_36_6 : leaf16_36_6.inRoots := high_row leaf16_36_6 high36 36 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_36_7 : leaf16_36_7.compact = true := by decide +kernel
theorem rootleaf16_36_7 : leaf16_36_7.inRoots := high_row leaf16_36_7 high36 36 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_36_8 : leaf16_36_8.compact = true := by decide +kernel
theorem rootleaf16_36_8 : leaf16_36_8.inRoots := high_row leaf16_36_8 high36 36 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_36_9 : leaf16_36_9.compact = true := by decide +kernel
theorem rootleaf16_36_9 : leaf16_36_9.inRoots := high_row leaf16_36_9 high36 36 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_36_10 : leaf16_36_10.compact = true := by decide +kernel
theorem rootleaf16_36_10 : leaf16_36_10.inRoots := high_row leaf16_36_10 high36 36 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_36_11 : leaf16_36_11.compact = true := by decide +kernel
theorem rootleaf16_36_11 : leaf16_36_11.inRoots := high_row leaf16_36_11 high36 36 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_36_12 : leaf16_36_12.compact = true := by decide +kernel
theorem rootleaf16_36_12 : leaf16_36_12.inRoots := high_row leaf16_36_12 high36 36 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_36_13 : leaf16_36_13.compact = true := by decide +kernel
theorem rootleaf16_36_13 : leaf16_36_13.inRoots := high_row leaf16_36_13 high36 36 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_36_14 : leaf16_36_14.compact = true := by decide +kernel
theorem rootleaf16_36_14 : leaf16_36_14.inRoots := high_row leaf16_36_14 high36 36 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_36_15 : leaf16_36_15.compact = true := by decide +kernel
theorem rootleaf16_36_15 : leaf16_36_15.inRoots := high_row leaf16_36_15 high36 36 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_36 : tier16_36.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_36_0,coverleaf16_36_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_36_2,coverleaf16_36_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_36_4,coverleaf16_36_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_36_6,coverleaf16_36_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_36_8,coverleaf16_36_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_36_10,coverleaf16_36_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_36_12,coverleaf16_36_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_36_14,coverleaf16_36_15⟩)⟩)⟩)⟩)
theorem rooted16_36 : tier16_36.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_36_0 rootleaf16_36_1) (Bank.branchRoots rootleaf16_36_2 rootleaf16_36_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_36_4 rootleaf16_36_5) (Bank.branchRoots rootleaf16_36_6 rootleaf16_36_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_36_8 rootleaf16_36_9) (Bank.branchRoots rootleaf16_36_10 rootleaf16_36_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_36_12 rootleaf16_36_13) (Bank.branchRoots rootleaf16_36_14 rootleaf16_36_15))))
end T17.Maps.Layers
