import T17.MapSection16_006
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_6_0 : leaf16_6_0.compact = true := by decide +kernel
theorem rootleaf16_6_0 : leaf16_6_0.inRoots := high_row leaf16_6_0 high6 6 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_6_1 : leaf16_6_1.compact = true := by decide +kernel
theorem rootleaf16_6_1 : leaf16_6_1.inRoots := high_row leaf16_6_1 high6 6 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_6_2 : leaf16_6_2.compact = true := by decide +kernel
theorem rootleaf16_6_2 : leaf16_6_2.inRoots := high_row leaf16_6_2 high6 6 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_6_3 : leaf16_6_3.compact = true := by decide +kernel
theorem rootleaf16_6_3 : leaf16_6_3.inRoots := high_row leaf16_6_3 high6 6 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_6_4 : leaf16_6_4.compact = true := by decide +kernel
theorem rootleaf16_6_4 : leaf16_6_4.inRoots := high_row leaf16_6_4 high6 6 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_6_5 : leaf16_6_5.compact = true := by decide +kernel
theorem rootleaf16_6_5 : leaf16_6_5.inRoots := high_row leaf16_6_5 high6 6 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_6_6 : leaf16_6_6.compact = true := by decide +kernel
theorem rootleaf16_6_6 : leaf16_6_6.inRoots := high_row leaf16_6_6 high6 6 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_6_7 : leaf16_6_7.compact = true := by decide +kernel
theorem rootleaf16_6_7 : leaf16_6_7.inRoots := high_row leaf16_6_7 high6 6 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_6_8 : leaf16_6_8.compact = true := by decide +kernel
theorem rootleaf16_6_8 : leaf16_6_8.inRoots := high_row leaf16_6_8 high6 6 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_6_9 : leaf16_6_9.compact = true := by decide +kernel
theorem rootleaf16_6_9 : leaf16_6_9.inRoots := high_row leaf16_6_9 high6 6 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_6_10 : leaf16_6_10.compact = true := by decide +kernel
theorem rootleaf16_6_10 : leaf16_6_10.inRoots := high_row leaf16_6_10 high6 6 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_6_11 : leaf16_6_11.compact = true := by decide +kernel
theorem rootleaf16_6_11 : leaf16_6_11.inRoots := high_row leaf16_6_11 high6 6 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_6_12 : leaf16_6_12.compact = true := by decide +kernel
theorem rootleaf16_6_12 : leaf16_6_12.inRoots := high_row leaf16_6_12 high6 6 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_6_13 : leaf16_6_13.compact = true := by decide +kernel
theorem rootleaf16_6_13 : leaf16_6_13.inRoots := high_row leaf16_6_13 high6 6 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_6_14 : leaf16_6_14.compact = true := by decide +kernel
theorem rootleaf16_6_14 : leaf16_6_14.inRoots := high_row leaf16_6_14 high6 6 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_6_15 : leaf16_6_15.compact = true := by decide +kernel
theorem rootleaf16_6_15 : leaf16_6_15.inRoots := high_row leaf16_6_15 high6 6 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_6 : tier16_6.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_6_0,coverleaf16_6_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_6_2,coverleaf16_6_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_6_4,coverleaf16_6_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_6_6,coverleaf16_6_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_6_8,coverleaf16_6_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_6_10,coverleaf16_6_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_6_12,coverleaf16_6_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_6_14,coverleaf16_6_15⟩)⟩)⟩)⟩)
theorem rooted16_6 : tier16_6.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_6_0 rootleaf16_6_1) (Bank.branchRoots rootleaf16_6_2 rootleaf16_6_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_6_4 rootleaf16_6_5) (Bank.branchRoots rootleaf16_6_6 rootleaf16_6_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_6_8 rootleaf16_6_9) (Bank.branchRoots rootleaf16_6_10 rootleaf16_6_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_6_12 rootleaf16_6_13) (Bank.branchRoots rootleaf16_6_14 rootleaf16_6_15))))
end T17.Maps.Layers
