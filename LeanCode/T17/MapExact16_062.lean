import T17.MapSection16_062
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_62_0 : leaf16_62_0.compact = true := by decide +kernel
theorem rootleaf16_62_0 : leaf16_62_0.inRoots := high_row leaf16_62_0 high62 62 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_62_1 : leaf16_62_1.compact = true := by decide +kernel
theorem rootleaf16_62_1 : leaf16_62_1.inRoots := high_row leaf16_62_1 high62 62 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_62_2 : leaf16_62_2.compact = true := by decide +kernel
theorem rootleaf16_62_2 : leaf16_62_2.inRoots := high_row leaf16_62_2 high62 62 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_62_3 : leaf16_62_3.compact = true := by decide +kernel
theorem rootleaf16_62_3 : leaf16_62_3.inRoots := high_row leaf16_62_3 high62 62 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_62_4 : leaf16_62_4.compact = true := by decide +kernel
theorem rootleaf16_62_4 : leaf16_62_4.inRoots := high_row leaf16_62_4 high62 62 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_62_5 : leaf16_62_5.compact = true := by decide +kernel
theorem rootleaf16_62_5 : leaf16_62_5.inRoots := high_row leaf16_62_5 high62 62 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_62_6 : leaf16_62_6.compact = true := by decide +kernel
theorem rootleaf16_62_6 : leaf16_62_6.inRoots := high_row leaf16_62_6 high62 62 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_62_7 : leaf16_62_7.compact = true := by decide +kernel
theorem rootleaf16_62_7 : leaf16_62_7.inRoots := high_row leaf16_62_7 high62 62 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_62_8 : leaf16_62_8.compact = true := by decide +kernel
theorem rootleaf16_62_8 : leaf16_62_8.inRoots := high_row leaf16_62_8 high62 62 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_62_9 : leaf16_62_9.compact = true := by decide +kernel
theorem rootleaf16_62_9 : leaf16_62_9.inRoots := high_row leaf16_62_9 high62 62 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_62_10 : leaf16_62_10.compact = true := by decide +kernel
theorem rootleaf16_62_10 : leaf16_62_10.inRoots := high_row leaf16_62_10 high62 62 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_62_11 : leaf16_62_11.compact = true := by decide +kernel
theorem rootleaf16_62_11 : leaf16_62_11.inRoots := high_row leaf16_62_11 high62 62 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_62_12 : leaf16_62_12.compact = true := by decide +kernel
theorem rootleaf16_62_12 : leaf16_62_12.inRoots := high_row leaf16_62_12 high62 62 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_62_13 : leaf16_62_13.compact = true := by decide +kernel
theorem rootleaf16_62_13 : leaf16_62_13.inRoots := high_row leaf16_62_13 high62 62 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_62_14 : leaf16_62_14.compact = true := by decide +kernel
theorem rootleaf16_62_14 : leaf16_62_14.inRoots := high_row leaf16_62_14 high62 62 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_62_15 : leaf16_62_15.compact = true := by decide +kernel
theorem rootleaf16_62_15 : leaf16_62_15.inRoots := high_row leaf16_62_15 high62 62 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_62 : tier16_62.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_62_0,coverleaf16_62_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_62_2,coverleaf16_62_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_62_4,coverleaf16_62_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_62_6,coverleaf16_62_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_62_8,coverleaf16_62_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_62_10,coverleaf16_62_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_62_12,coverleaf16_62_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_62_14,coverleaf16_62_15⟩)⟩)⟩)⟩)
theorem rooted16_62 : tier16_62.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_62_0 rootleaf16_62_1) (Bank.branchRoots rootleaf16_62_2 rootleaf16_62_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_62_4 rootleaf16_62_5) (Bank.branchRoots rootleaf16_62_6 rootleaf16_62_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_62_8 rootleaf16_62_9) (Bank.branchRoots rootleaf16_62_10 rootleaf16_62_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_62_12 rootleaf16_62_13) (Bank.branchRoots rootleaf16_62_14 rootleaf16_62_15))))
end T17.Maps.Layers
