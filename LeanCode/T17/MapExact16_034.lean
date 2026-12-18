import T17.MapSection16_034
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_34_0 : leaf16_34_0.compact = true := by decide +kernel
theorem rootleaf16_34_0 : leaf16_34_0.inRoots := high_row leaf16_34_0 high34 34 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_34_1 : leaf16_34_1.compact = true := by decide +kernel
theorem rootleaf16_34_1 : leaf16_34_1.inRoots := high_row leaf16_34_1 high34 34 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_34_2 : leaf16_34_2.compact = true := by decide +kernel
theorem rootleaf16_34_2 : leaf16_34_2.inRoots := high_row leaf16_34_2 high34 34 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_34_3 : leaf16_34_3.compact = true := by decide +kernel
theorem rootleaf16_34_3 : leaf16_34_3.inRoots := high_row leaf16_34_3 high34 34 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_34_4 : leaf16_34_4.compact = true := by decide +kernel
theorem rootleaf16_34_4 : leaf16_34_4.inRoots := high_row leaf16_34_4 high34 34 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_34_5 : leaf16_34_5.compact = true := by decide +kernel
theorem rootleaf16_34_5 : leaf16_34_5.inRoots := high_row leaf16_34_5 high34 34 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_34_6 : leaf16_34_6.compact = true := by decide +kernel
theorem rootleaf16_34_6 : leaf16_34_6.inRoots := high_row leaf16_34_6 high34 34 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_34_7 : leaf16_34_7.compact = true := by decide +kernel
theorem rootleaf16_34_7 : leaf16_34_7.inRoots := high_row leaf16_34_7 high34 34 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_34_8 : leaf16_34_8.compact = true := by decide +kernel
theorem rootleaf16_34_8 : leaf16_34_8.inRoots := high_row leaf16_34_8 high34 34 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_34_9 : leaf16_34_9.compact = true := by decide +kernel
theorem rootleaf16_34_9 : leaf16_34_9.inRoots := high_row leaf16_34_9 high34 34 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_34_10 : leaf16_34_10.compact = true := by decide +kernel
theorem rootleaf16_34_10 : leaf16_34_10.inRoots := high_row leaf16_34_10 high34 34 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_34_11 : leaf16_34_11.compact = true := by decide +kernel
theorem rootleaf16_34_11 : leaf16_34_11.inRoots := high_row leaf16_34_11 high34 34 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_34_12 : leaf16_34_12.compact = true := by decide +kernel
theorem rootleaf16_34_12 : leaf16_34_12.inRoots := high_row leaf16_34_12 high34 34 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_34_13 : leaf16_34_13.compact = true := by decide +kernel
theorem rootleaf16_34_13 : leaf16_34_13.inRoots := high_row leaf16_34_13 high34 34 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_34_14 : leaf16_34_14.compact = true := by decide +kernel
theorem rootleaf16_34_14 : leaf16_34_14.inRoots := high_row leaf16_34_14 high34 34 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_34_15 : leaf16_34_15.compact = true := by decide +kernel
theorem rootleaf16_34_15 : leaf16_34_15.inRoots := high_row leaf16_34_15 high34 34 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_34 : tier16_34.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_34_0,coverleaf16_34_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_34_2,coverleaf16_34_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_34_4,coverleaf16_34_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_34_6,coverleaf16_34_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_34_8,coverleaf16_34_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_34_10,coverleaf16_34_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_34_12,coverleaf16_34_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_34_14,coverleaf16_34_15⟩)⟩)⟩)⟩)
theorem rooted16_34 : tier16_34.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_34_0 rootleaf16_34_1) (Bank.branchRoots rootleaf16_34_2 rootleaf16_34_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_34_4 rootleaf16_34_5) (Bank.branchRoots rootleaf16_34_6 rootleaf16_34_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_34_8 rootleaf16_34_9) (Bank.branchRoots rootleaf16_34_10 rootleaf16_34_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_34_12 rootleaf16_34_13) (Bank.branchRoots rootleaf16_34_14 rootleaf16_34_15))))
end T17.Maps.Layers
