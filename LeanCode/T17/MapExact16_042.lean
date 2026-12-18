import T17.MapSection16_042
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_42_0 : leaf16_42_0.compact = true := by decide +kernel
theorem rootleaf16_42_0 : leaf16_42_0.inRoots := high_row leaf16_42_0 high42 42 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_42_1 : leaf16_42_1.compact = true := by decide +kernel
theorem rootleaf16_42_1 : leaf16_42_1.inRoots := high_row leaf16_42_1 high42 42 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_42_2 : leaf16_42_2.compact = true := by decide +kernel
theorem rootleaf16_42_2 : leaf16_42_2.inRoots := high_row leaf16_42_2 high42 42 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_42_3 : leaf16_42_3.compact = true := by decide +kernel
theorem rootleaf16_42_3 : leaf16_42_3.inRoots := high_row leaf16_42_3 high42 42 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_42_4 : leaf16_42_4.compact = true := by decide +kernel
theorem rootleaf16_42_4 : leaf16_42_4.inRoots := high_row leaf16_42_4 high42 42 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_42_5 : leaf16_42_5.compact = true := by decide +kernel
theorem rootleaf16_42_5 : leaf16_42_5.inRoots := high_row leaf16_42_5 high42 42 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_42_6 : leaf16_42_6.compact = true := by decide +kernel
theorem rootleaf16_42_6 : leaf16_42_6.inRoots := high_row leaf16_42_6 high42 42 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_42_7 : leaf16_42_7.compact = true := by decide +kernel
theorem rootleaf16_42_7 : leaf16_42_7.inRoots := high_row leaf16_42_7 high42 42 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_42_8 : leaf16_42_8.compact = true := by decide +kernel
theorem rootleaf16_42_8 : leaf16_42_8.inRoots := high_row leaf16_42_8 high42 42 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_42_9 : leaf16_42_9.compact = true := by decide +kernel
theorem rootleaf16_42_9 : leaf16_42_9.inRoots := high_row leaf16_42_9 high42 42 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_42_10 : leaf16_42_10.compact = true := by decide +kernel
theorem rootleaf16_42_10 : leaf16_42_10.inRoots := high_row leaf16_42_10 high42 42 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_42_11 : leaf16_42_11.compact = true := by decide +kernel
theorem rootleaf16_42_11 : leaf16_42_11.inRoots := high_row leaf16_42_11 high42 42 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_42_12 : leaf16_42_12.compact = true := by decide +kernel
theorem rootleaf16_42_12 : leaf16_42_12.inRoots := high_row leaf16_42_12 high42 42 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_42_13 : leaf16_42_13.compact = true := by decide +kernel
theorem rootleaf16_42_13 : leaf16_42_13.inRoots := high_row leaf16_42_13 high42 42 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_42_14 : leaf16_42_14.compact = true := by decide +kernel
theorem rootleaf16_42_14 : leaf16_42_14.inRoots := high_row leaf16_42_14 high42 42 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_42_15 : leaf16_42_15.compact = true := by decide +kernel
theorem rootleaf16_42_15 : leaf16_42_15.inRoots := high_row leaf16_42_15 high42 42 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_42 : tier16_42.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_42_0,coverleaf16_42_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_42_2,coverleaf16_42_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_42_4,coverleaf16_42_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_42_6,coverleaf16_42_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_42_8,coverleaf16_42_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_42_10,coverleaf16_42_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_42_12,coverleaf16_42_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_42_14,coverleaf16_42_15⟩)⟩)⟩)⟩)
theorem rooted16_42 : tier16_42.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_42_0 rootleaf16_42_1) (Bank.branchRoots rootleaf16_42_2 rootleaf16_42_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_42_4 rootleaf16_42_5) (Bank.branchRoots rootleaf16_42_6 rootleaf16_42_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_42_8 rootleaf16_42_9) (Bank.branchRoots rootleaf16_42_10 rootleaf16_42_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_42_12 rootleaf16_42_13) (Bank.branchRoots rootleaf16_42_14 rootleaf16_42_15))))
end T17.Maps.Layers
