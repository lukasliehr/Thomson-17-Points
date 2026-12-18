import T17.MapSection16_061
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_61_0 : leaf16_61_0.compact = true := by decide +kernel
theorem rootleaf16_61_0 : leaf16_61_0.inRoots := high_row leaf16_61_0 high61 61 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_61_1 : leaf16_61_1.compact = true := by decide +kernel
theorem rootleaf16_61_1 : leaf16_61_1.inRoots := high_row leaf16_61_1 high61 61 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_61_2 : leaf16_61_2.compact = true := by decide +kernel
theorem rootleaf16_61_2 : leaf16_61_2.inRoots := high_row leaf16_61_2 high61 61 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_61_3 : leaf16_61_3.compact = true := by decide +kernel
theorem rootleaf16_61_3 : leaf16_61_3.inRoots := high_row leaf16_61_3 high61 61 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_61_4 : leaf16_61_4.compact = true := by decide +kernel
theorem rootleaf16_61_4 : leaf16_61_4.inRoots := high_row leaf16_61_4 high61 61 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_61_5 : leaf16_61_5.compact = true := by decide +kernel
theorem rootleaf16_61_5 : leaf16_61_5.inRoots := high_row leaf16_61_5 high61 61 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_61_6 : leaf16_61_6.compact = true := by decide +kernel
theorem rootleaf16_61_6 : leaf16_61_6.inRoots := high_row leaf16_61_6 high61 61 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_61_7 : leaf16_61_7.compact = true := by decide +kernel
theorem rootleaf16_61_7 : leaf16_61_7.inRoots := high_row leaf16_61_7 high61 61 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_61_8 : leaf16_61_8.compact = true := by decide +kernel
theorem rootleaf16_61_8 : leaf16_61_8.inRoots := high_row leaf16_61_8 high61 61 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_61_9 : leaf16_61_9.compact = true := by decide +kernel
theorem rootleaf16_61_9 : leaf16_61_9.inRoots := high_row leaf16_61_9 high61 61 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_61_10 : leaf16_61_10.compact = true := by decide +kernel
theorem rootleaf16_61_10 : leaf16_61_10.inRoots := high_row leaf16_61_10 high61 61 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_61_11 : leaf16_61_11.compact = true := by decide +kernel
theorem rootleaf16_61_11 : leaf16_61_11.inRoots := high_row leaf16_61_11 high61 61 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_61_12 : leaf16_61_12.compact = true := by decide +kernel
theorem rootleaf16_61_12 : leaf16_61_12.inRoots := high_row leaf16_61_12 high61 61 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_61_13 : leaf16_61_13.compact = true := by decide +kernel
theorem rootleaf16_61_13 : leaf16_61_13.inRoots := high_row leaf16_61_13 high61 61 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_61_14 : leaf16_61_14.compact = true := by decide +kernel
theorem rootleaf16_61_14 : leaf16_61_14.inRoots := high_row leaf16_61_14 high61 61 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_61_15 : leaf16_61_15.compact = true := by decide +kernel
theorem rootleaf16_61_15 : leaf16_61_15.inRoots := high_row leaf16_61_15 high61 61 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_61 : tier16_61.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_61_0,coverleaf16_61_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_61_2,coverleaf16_61_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_61_4,coverleaf16_61_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_61_6,coverleaf16_61_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_61_8,coverleaf16_61_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_61_10,coverleaf16_61_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_61_12,coverleaf16_61_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_61_14,coverleaf16_61_15⟩)⟩)⟩)⟩)
theorem rooted16_61 : tier16_61.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_61_0 rootleaf16_61_1) (Bank.branchRoots rootleaf16_61_2 rootleaf16_61_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_61_4 rootleaf16_61_5) (Bank.branchRoots rootleaf16_61_6 rootleaf16_61_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_61_8 rootleaf16_61_9) (Bank.branchRoots rootleaf16_61_10 rootleaf16_61_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_61_12 rootleaf16_61_13) (Bank.branchRoots rootleaf16_61_14 rootleaf16_61_15))))
end T17.Maps.Layers
