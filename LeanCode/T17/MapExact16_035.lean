import T17.MapSection16_035
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_35_0 : leaf16_35_0.compact = true := by decide +kernel
theorem rootleaf16_35_0 : leaf16_35_0.inRoots := high_row leaf16_35_0 high35 35 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_35_1 : leaf16_35_1.compact = true := by decide +kernel
theorem rootleaf16_35_1 : leaf16_35_1.inRoots := high_row leaf16_35_1 high35 35 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_35_2 : leaf16_35_2.compact = true := by decide +kernel
theorem rootleaf16_35_2 : leaf16_35_2.inRoots := high_row leaf16_35_2 high35 35 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_35_3 : leaf16_35_3.compact = true := by decide +kernel
theorem rootleaf16_35_3 : leaf16_35_3.inRoots := high_row leaf16_35_3 high35 35 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_35_4 : leaf16_35_4.compact = true := by decide +kernel
theorem rootleaf16_35_4 : leaf16_35_4.inRoots := high_row leaf16_35_4 high35 35 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_35_5 : leaf16_35_5.compact = true := by decide +kernel
theorem rootleaf16_35_5 : leaf16_35_5.inRoots := high_row leaf16_35_5 high35 35 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_35_6 : leaf16_35_6.compact = true := by decide +kernel
theorem rootleaf16_35_6 : leaf16_35_6.inRoots := high_row leaf16_35_6 high35 35 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_35_7 : leaf16_35_7.compact = true := by decide +kernel
theorem rootleaf16_35_7 : leaf16_35_7.inRoots := high_row leaf16_35_7 high35 35 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_35_8 : leaf16_35_8.compact = true := by decide +kernel
theorem rootleaf16_35_8 : leaf16_35_8.inRoots := high_row leaf16_35_8 high35 35 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_35_9 : leaf16_35_9.compact = true := by decide +kernel
theorem rootleaf16_35_9 : leaf16_35_9.inRoots := high_row leaf16_35_9 high35 35 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_35_10 : leaf16_35_10.compact = true := by decide +kernel
theorem rootleaf16_35_10 : leaf16_35_10.inRoots := high_row leaf16_35_10 high35 35 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_35_11 : leaf16_35_11.compact = true := by decide +kernel
theorem rootleaf16_35_11 : leaf16_35_11.inRoots := high_row leaf16_35_11 high35 35 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_35_12 : leaf16_35_12.compact = true := by decide +kernel
theorem rootleaf16_35_12 : leaf16_35_12.inRoots := high_row leaf16_35_12 high35 35 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_35_13 : leaf16_35_13.compact = true := by decide +kernel
theorem rootleaf16_35_13 : leaf16_35_13.inRoots := high_row leaf16_35_13 high35 35 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_35_14 : leaf16_35_14.compact = true := by decide +kernel
theorem rootleaf16_35_14 : leaf16_35_14.inRoots := high_row leaf16_35_14 high35 35 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_35_15 : leaf16_35_15.compact = true := by decide +kernel
theorem rootleaf16_35_15 : leaf16_35_15.inRoots := high_row leaf16_35_15 high35 35 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_35 : tier16_35.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_35_0,coverleaf16_35_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_35_2,coverleaf16_35_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_35_4,coverleaf16_35_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_35_6,coverleaf16_35_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_35_8,coverleaf16_35_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_35_10,coverleaf16_35_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_35_12,coverleaf16_35_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_35_14,coverleaf16_35_15⟩)⟩)⟩)⟩)
theorem rooted16_35 : tier16_35.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_35_0 rootleaf16_35_1) (Bank.branchRoots rootleaf16_35_2 rootleaf16_35_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_35_4 rootleaf16_35_5) (Bank.branchRoots rootleaf16_35_6 rootleaf16_35_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_35_8 rootleaf16_35_9) (Bank.branchRoots rootleaf16_35_10 rootleaf16_35_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_35_12 rootleaf16_35_13) (Bank.branchRoots rootleaf16_35_14 rootleaf16_35_15))))
end T17.Maps.Layers
