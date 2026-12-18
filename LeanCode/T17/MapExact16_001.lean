import T17.MapSection16_001
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_1_0 : leaf16_1_0.compact = true := by decide +kernel
theorem rootleaf16_1_0 : leaf16_1_0.inRoots := high_row leaf16_1_0 high1 1 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_1_1 : leaf16_1_1.compact = true := by decide +kernel
theorem rootleaf16_1_1 : leaf16_1_1.inRoots := high_row leaf16_1_1 high1 1 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_1_2 : leaf16_1_2.compact = true := by decide +kernel
theorem rootleaf16_1_2 : leaf16_1_2.inRoots := high_row leaf16_1_2 high1 1 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_1_3 : leaf16_1_3.compact = true := by decide +kernel
theorem rootleaf16_1_3 : leaf16_1_3.inRoots := high_row leaf16_1_3 high1 1 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_1_4 : leaf16_1_4.compact = true := by decide +kernel
theorem rootleaf16_1_4 : leaf16_1_4.inRoots := high_row leaf16_1_4 high1 1 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_1_5 : leaf16_1_5.compact = true := by decide +kernel
theorem rootleaf16_1_5 : leaf16_1_5.inRoots := high_row leaf16_1_5 high1 1 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_1_6 : leaf16_1_6.compact = true := by decide +kernel
theorem rootleaf16_1_6 : leaf16_1_6.inRoots := high_row leaf16_1_6 high1 1 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_1_7 : leaf16_1_7.compact = true := by decide +kernel
theorem rootleaf16_1_7 : leaf16_1_7.inRoots := high_row leaf16_1_7 high1 1 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_1_8 : leaf16_1_8.compact = true := by decide +kernel
theorem rootleaf16_1_8 : leaf16_1_8.inRoots := high_row leaf16_1_8 high1 1 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_1_9 : leaf16_1_9.compact = true := by decide +kernel
theorem rootleaf16_1_9 : leaf16_1_9.inRoots := high_row leaf16_1_9 high1 1 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_1_10 : leaf16_1_10.compact = true := by decide +kernel
theorem rootleaf16_1_10 : leaf16_1_10.inRoots := high_row leaf16_1_10 high1 1 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_1_11 : leaf16_1_11.compact = true := by decide +kernel
theorem rootleaf16_1_11 : leaf16_1_11.inRoots := high_row leaf16_1_11 high1 1 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_1_12 : leaf16_1_12.compact = true := by decide +kernel
theorem rootleaf16_1_12 : leaf16_1_12.inRoots := high_row leaf16_1_12 high1 1 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_1_13 : leaf16_1_13.compact = true := by decide +kernel
theorem rootleaf16_1_13 : leaf16_1_13.inRoots := high_row leaf16_1_13 high1 1 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_1_14 : leaf16_1_14.compact = true := by decide +kernel
theorem rootleaf16_1_14 : leaf16_1_14.inRoots := high_row leaf16_1_14 high1 1 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_1_15 : leaf16_1_15.compact = true := by decide +kernel
theorem rootleaf16_1_15 : leaf16_1_15.inRoots := high_row leaf16_1_15 high1 1 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_1 : tier16_1.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_1_0,coverleaf16_1_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_1_2,coverleaf16_1_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_1_4,coverleaf16_1_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_1_6,coverleaf16_1_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_1_8,coverleaf16_1_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_1_10,coverleaf16_1_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_1_12,coverleaf16_1_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_1_14,coverleaf16_1_15⟩)⟩)⟩)⟩)
theorem rooted16_1 : tier16_1.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_1_0 rootleaf16_1_1) (Bank.branchRoots rootleaf16_1_2 rootleaf16_1_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_1_4 rootleaf16_1_5) (Bank.branchRoots rootleaf16_1_6 rootleaf16_1_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_1_8 rootleaf16_1_9) (Bank.branchRoots rootleaf16_1_10 rootleaf16_1_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_1_12 rootleaf16_1_13) (Bank.branchRoots rootleaf16_1_14 rootleaf16_1_15))))
end T17.Maps.Layers
