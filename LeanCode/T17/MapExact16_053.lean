import T17.MapSection16_053
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_53_0 : leaf16_53_0.compact = true := by decide +kernel
theorem rootleaf16_53_0 : leaf16_53_0.inRoots := high_row leaf16_53_0 high53 53 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_53_1 : leaf16_53_1.compact = true := by decide +kernel
theorem rootleaf16_53_1 : leaf16_53_1.inRoots := high_row leaf16_53_1 high53 53 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_53_2 : leaf16_53_2.compact = true := by decide +kernel
theorem rootleaf16_53_2 : leaf16_53_2.inRoots := high_row leaf16_53_2 high53 53 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_53_3 : leaf16_53_3.compact = true := by decide +kernel
theorem rootleaf16_53_3 : leaf16_53_3.inRoots := high_row leaf16_53_3 high53 53 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_53_4 : leaf16_53_4.compact = true := by decide +kernel
theorem rootleaf16_53_4 : leaf16_53_4.inRoots := high_row leaf16_53_4 high53 53 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_53_5 : leaf16_53_5.compact = true := by decide +kernel
theorem rootleaf16_53_5 : leaf16_53_5.inRoots := high_row leaf16_53_5 high53 53 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_53_6 : leaf16_53_6.compact = true := by decide +kernel
theorem rootleaf16_53_6 : leaf16_53_6.inRoots := high_row leaf16_53_6 high53 53 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_53_7 : leaf16_53_7.compact = true := by decide +kernel
theorem rootleaf16_53_7 : leaf16_53_7.inRoots := high_row leaf16_53_7 high53 53 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_53_8 : leaf16_53_8.compact = true := by decide +kernel
theorem rootleaf16_53_8 : leaf16_53_8.inRoots := high_row leaf16_53_8 high53 53 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_53_9 : leaf16_53_9.compact = true := by decide +kernel
theorem rootleaf16_53_9 : leaf16_53_9.inRoots := high_row leaf16_53_9 high53 53 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_53_10 : leaf16_53_10.compact = true := by decide +kernel
theorem rootleaf16_53_10 : leaf16_53_10.inRoots := high_row leaf16_53_10 high53 53 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_53_11 : leaf16_53_11.compact = true := by decide +kernel
theorem rootleaf16_53_11 : leaf16_53_11.inRoots := high_row leaf16_53_11 high53 53 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_53_12 : leaf16_53_12.compact = true := by decide +kernel
theorem rootleaf16_53_12 : leaf16_53_12.inRoots := high_row leaf16_53_12 high53 53 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_53_13 : leaf16_53_13.compact = true := by decide +kernel
theorem rootleaf16_53_13 : leaf16_53_13.inRoots := high_row leaf16_53_13 high53 53 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_53_14 : leaf16_53_14.compact = true := by decide +kernel
theorem rootleaf16_53_14 : leaf16_53_14.inRoots := high_row leaf16_53_14 high53 53 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_53_15 : leaf16_53_15.compact = true := by decide +kernel
theorem rootleaf16_53_15 : leaf16_53_15.inRoots := high_row leaf16_53_15 high53 53 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_53 : tier16_53.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_53_0,coverleaf16_53_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_53_2,coverleaf16_53_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_53_4,coverleaf16_53_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_53_6,coverleaf16_53_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_53_8,coverleaf16_53_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_53_10,coverleaf16_53_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_53_12,coverleaf16_53_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_53_14,coverleaf16_53_15⟩)⟩)⟩)⟩)
theorem rooted16_53 : tier16_53.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_53_0 rootleaf16_53_1) (Bank.branchRoots rootleaf16_53_2 rootleaf16_53_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_53_4 rootleaf16_53_5) (Bank.branchRoots rootleaf16_53_6 rootleaf16_53_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_53_8 rootleaf16_53_9) (Bank.branchRoots rootleaf16_53_10 rootleaf16_53_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_53_12 rootleaf16_53_13) (Bank.branchRoots rootleaf16_53_14 rootleaf16_53_15))))
end T17.Maps.Layers
