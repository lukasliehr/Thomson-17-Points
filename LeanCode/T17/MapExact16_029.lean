import T17.MapSection16_029
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_29_0 : leaf16_29_0.compact = true := by decide +kernel
theorem rootleaf16_29_0 : leaf16_29_0.inRoots := high_row leaf16_29_0 high29 29 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_29_1 : leaf16_29_1.compact = true := by decide +kernel
theorem rootleaf16_29_1 : leaf16_29_1.inRoots := high_row leaf16_29_1 high29 29 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_29_2 : leaf16_29_2.compact = true := by decide +kernel
theorem rootleaf16_29_2 : leaf16_29_2.inRoots := high_row leaf16_29_2 high29 29 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_29_3 : leaf16_29_3.compact = true := by decide +kernel
theorem rootleaf16_29_3 : leaf16_29_3.inRoots := high_row leaf16_29_3 high29 29 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_29_4 : leaf16_29_4.compact = true := by decide +kernel
theorem rootleaf16_29_4 : leaf16_29_4.inRoots := high_row leaf16_29_4 high29 29 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_29_5 : leaf16_29_5.compact = true := by decide +kernel
theorem rootleaf16_29_5 : leaf16_29_5.inRoots := high_row leaf16_29_5 high29 29 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_29_6 : leaf16_29_6.compact = true := by decide +kernel
theorem rootleaf16_29_6 : leaf16_29_6.inRoots := high_row leaf16_29_6 high29 29 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_29_7 : leaf16_29_7.compact = true := by decide +kernel
theorem rootleaf16_29_7 : leaf16_29_7.inRoots := high_row leaf16_29_7 high29 29 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_29_8 : leaf16_29_8.compact = true := by decide +kernel
theorem rootleaf16_29_8 : leaf16_29_8.inRoots := high_row leaf16_29_8 high29 29 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_29_9 : leaf16_29_9.compact = true := by decide +kernel
theorem rootleaf16_29_9 : leaf16_29_9.inRoots := high_row leaf16_29_9 high29 29 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_29_10 : leaf16_29_10.compact = true := by decide +kernel
theorem rootleaf16_29_10 : leaf16_29_10.inRoots := high_row leaf16_29_10 high29 29 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_29_11 : leaf16_29_11.compact = true := by decide +kernel
theorem rootleaf16_29_11 : leaf16_29_11.inRoots := high_row leaf16_29_11 high29 29 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_29_12 : leaf16_29_12.compact = true := by decide +kernel
theorem rootleaf16_29_12 : leaf16_29_12.inRoots := high_row leaf16_29_12 high29 29 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_29_13 : leaf16_29_13.compact = true := by decide +kernel
theorem rootleaf16_29_13 : leaf16_29_13.inRoots := high_row leaf16_29_13 high29 29 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_29_14 : leaf16_29_14.compact = true := by decide +kernel
theorem rootleaf16_29_14 : leaf16_29_14.inRoots := high_row leaf16_29_14 high29 29 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_29_15 : leaf16_29_15.compact = true := by decide +kernel
theorem rootleaf16_29_15 : leaf16_29_15.inRoots := high_row leaf16_29_15 high29 29 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_29 : tier16_29.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_29_0,coverleaf16_29_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_29_2,coverleaf16_29_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_29_4,coverleaf16_29_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_29_6,coverleaf16_29_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_29_8,coverleaf16_29_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_29_10,coverleaf16_29_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_29_12,coverleaf16_29_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_29_14,coverleaf16_29_15⟩)⟩)⟩)⟩)
theorem rooted16_29 : tier16_29.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_29_0 rootleaf16_29_1) (Bank.branchRoots rootleaf16_29_2 rootleaf16_29_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_29_4 rootleaf16_29_5) (Bank.branchRoots rootleaf16_29_6 rootleaf16_29_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_29_8 rootleaf16_29_9) (Bank.branchRoots rootleaf16_29_10 rootleaf16_29_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_29_12 rootleaf16_29_13) (Bank.branchRoots rootleaf16_29_14 rootleaf16_29_15))))
end T17.Maps.Layers
