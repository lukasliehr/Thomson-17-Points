import T17.MapSection16_013
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_13_0 : leaf16_13_0.compact = true := by decide +kernel
theorem rootleaf16_13_0 : leaf16_13_0.inRoots := high_row leaf16_13_0 high13 13 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_13_1 : leaf16_13_1.compact = true := by decide +kernel
theorem rootleaf16_13_1 : leaf16_13_1.inRoots := high_row leaf16_13_1 high13 13 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_13_2 : leaf16_13_2.compact = true := by decide +kernel
theorem rootleaf16_13_2 : leaf16_13_2.inRoots := high_row leaf16_13_2 high13 13 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_13_3 : leaf16_13_3.compact = true := by decide +kernel
theorem rootleaf16_13_3 : leaf16_13_3.inRoots := high_row leaf16_13_3 high13 13 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_13_4 : leaf16_13_4.compact = true := by decide +kernel
theorem rootleaf16_13_4 : leaf16_13_4.inRoots := high_row leaf16_13_4 high13 13 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_13_5 : leaf16_13_5.compact = true := by decide +kernel
theorem rootleaf16_13_5 : leaf16_13_5.inRoots := high_row leaf16_13_5 high13 13 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_13_6 : leaf16_13_6.compact = true := by decide +kernel
theorem rootleaf16_13_6 : leaf16_13_6.inRoots := high_row leaf16_13_6 high13 13 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_13_7 : leaf16_13_7.compact = true := by decide +kernel
theorem rootleaf16_13_7 : leaf16_13_7.inRoots := high_row leaf16_13_7 high13 13 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_13_8 : leaf16_13_8.compact = true := by decide +kernel
theorem rootleaf16_13_8 : leaf16_13_8.inRoots := high_row leaf16_13_8 high13 13 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_13_9 : leaf16_13_9.compact = true := by decide +kernel
theorem rootleaf16_13_9 : leaf16_13_9.inRoots := high_row leaf16_13_9 high13 13 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_13_10 : leaf16_13_10.compact = true := by decide +kernel
theorem rootleaf16_13_10 : leaf16_13_10.inRoots := high_row leaf16_13_10 high13 13 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_13_11 : leaf16_13_11.compact = true := by decide +kernel
theorem rootleaf16_13_11 : leaf16_13_11.inRoots := high_row leaf16_13_11 high13 13 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_13_12 : leaf16_13_12.compact = true := by decide +kernel
theorem rootleaf16_13_12 : leaf16_13_12.inRoots := high_row leaf16_13_12 high13 13 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_13_13 : leaf16_13_13.compact = true := by decide +kernel
theorem rootleaf16_13_13 : leaf16_13_13.inRoots := high_row leaf16_13_13 high13 13 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_13_14 : leaf16_13_14.compact = true := by decide +kernel
theorem rootleaf16_13_14 : leaf16_13_14.inRoots := high_row leaf16_13_14 high13 13 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_13_15 : leaf16_13_15.compact = true := by decide +kernel
theorem rootleaf16_13_15 : leaf16_13_15.inRoots := high_row leaf16_13_15 high13 13 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_13 : tier16_13.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_13_0,coverleaf16_13_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_13_2,coverleaf16_13_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_13_4,coverleaf16_13_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_13_6,coverleaf16_13_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_13_8,coverleaf16_13_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_13_10,coverleaf16_13_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_13_12,coverleaf16_13_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_13_14,coverleaf16_13_15⟩)⟩)⟩)⟩)
theorem rooted16_13 : tier16_13.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_13_0 rootleaf16_13_1) (Bank.branchRoots rootleaf16_13_2 rootleaf16_13_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_13_4 rootleaf16_13_5) (Bank.branchRoots rootleaf16_13_6 rootleaf16_13_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_13_8 rootleaf16_13_9) (Bank.branchRoots rootleaf16_13_10 rootleaf16_13_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_13_12 rootleaf16_13_13) (Bank.branchRoots rootleaf16_13_14 rootleaf16_13_15))))
end T17.Maps.Layers
