import T17.MapSection16_039
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_39_0 : leaf16_39_0.compact = true := by decide +kernel
theorem rootleaf16_39_0 : leaf16_39_0.inRoots := high_row leaf16_39_0 high39 39 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_39_1 : leaf16_39_1.compact = true := by decide +kernel
theorem rootleaf16_39_1 : leaf16_39_1.inRoots := high_row leaf16_39_1 high39 39 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_39_2 : leaf16_39_2.compact = true := by decide +kernel
theorem rootleaf16_39_2 : leaf16_39_2.inRoots := high_row leaf16_39_2 high39 39 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_39_3 : leaf16_39_3.compact = true := by decide +kernel
theorem rootleaf16_39_3 : leaf16_39_3.inRoots := high_row leaf16_39_3 high39 39 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_39_4 : leaf16_39_4.compact = true := by decide +kernel
theorem rootleaf16_39_4 : leaf16_39_4.inRoots := high_row leaf16_39_4 high39 39 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_39_5 : leaf16_39_5.compact = true := by decide +kernel
theorem rootleaf16_39_5 : leaf16_39_5.inRoots := high_row leaf16_39_5 high39 39 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_39_6 : leaf16_39_6.compact = true := by decide +kernel
theorem rootleaf16_39_6 : leaf16_39_6.inRoots := high_row leaf16_39_6 high39 39 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_39_7 : leaf16_39_7.compact = true := by decide +kernel
theorem rootleaf16_39_7 : leaf16_39_7.inRoots := high_row leaf16_39_7 high39 39 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_39_8 : leaf16_39_8.compact = true := by decide +kernel
theorem rootleaf16_39_8 : leaf16_39_8.inRoots := high_row leaf16_39_8 high39 39 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_39_9 : leaf16_39_9.compact = true := by decide +kernel
theorem rootleaf16_39_9 : leaf16_39_9.inRoots := high_row leaf16_39_9 high39 39 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_39_10 : leaf16_39_10.compact = true := by decide +kernel
theorem rootleaf16_39_10 : leaf16_39_10.inRoots := high_row leaf16_39_10 high39 39 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_39_11 : leaf16_39_11.compact = true := by decide +kernel
theorem rootleaf16_39_11 : leaf16_39_11.inRoots := high_row leaf16_39_11 high39 39 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_39_12 : leaf16_39_12.compact = true := by decide +kernel
theorem rootleaf16_39_12 : leaf16_39_12.inRoots := high_row leaf16_39_12 high39 39 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_39_13 : leaf16_39_13.compact = true := by decide +kernel
theorem rootleaf16_39_13 : leaf16_39_13.inRoots := high_row leaf16_39_13 high39 39 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_39_14 : leaf16_39_14.compact = true := by decide +kernel
theorem rootleaf16_39_14 : leaf16_39_14.inRoots := high_row leaf16_39_14 high39 39 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_39_15 : leaf16_39_15.compact = true := by decide +kernel
theorem rootleaf16_39_15 : leaf16_39_15.inRoots := high_row leaf16_39_15 high39 39 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_39 : tier16_39.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_39_0,coverleaf16_39_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_39_2,coverleaf16_39_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_39_4,coverleaf16_39_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_39_6,coverleaf16_39_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_39_8,coverleaf16_39_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_39_10,coverleaf16_39_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_39_12,coverleaf16_39_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_39_14,coverleaf16_39_15⟩)⟩)⟩)⟩)
theorem rooted16_39 : tier16_39.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_39_0 rootleaf16_39_1) (Bank.branchRoots rootleaf16_39_2 rootleaf16_39_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_39_4 rootleaf16_39_5) (Bank.branchRoots rootleaf16_39_6 rootleaf16_39_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_39_8 rootleaf16_39_9) (Bank.branchRoots rootleaf16_39_10 rootleaf16_39_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_39_12 rootleaf16_39_13) (Bank.branchRoots rootleaf16_39_14 rootleaf16_39_15))))
end T17.Maps.Layers
