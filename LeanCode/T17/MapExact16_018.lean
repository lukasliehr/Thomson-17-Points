import T17.MapSection16_018
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_18_0 : leaf16_18_0.compact = true := by decide +kernel
theorem rootleaf16_18_0 : leaf16_18_0.inRoots := high_row leaf16_18_0 high18 18 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_18_1 : leaf16_18_1.compact = true := by decide +kernel
theorem rootleaf16_18_1 : leaf16_18_1.inRoots := high_row leaf16_18_1 high18 18 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_18_2 : leaf16_18_2.compact = true := by decide +kernel
theorem rootleaf16_18_2 : leaf16_18_2.inRoots := high_row leaf16_18_2 high18 18 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_18_3 : leaf16_18_3.compact = true := by decide +kernel
theorem rootleaf16_18_3 : leaf16_18_3.inRoots := high_row leaf16_18_3 high18 18 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_18_4 : leaf16_18_4.compact = true := by decide +kernel
theorem rootleaf16_18_4 : leaf16_18_4.inRoots := high_row leaf16_18_4 high18 18 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_18_5 : leaf16_18_5.compact = true := by decide +kernel
theorem rootleaf16_18_5 : leaf16_18_5.inRoots := high_row leaf16_18_5 high18 18 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_18_6 : leaf16_18_6.compact = true := by decide +kernel
theorem rootleaf16_18_6 : leaf16_18_6.inRoots := high_row leaf16_18_6 high18 18 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_18_7 : leaf16_18_7.compact = true := by decide +kernel
theorem rootleaf16_18_7 : leaf16_18_7.inRoots := high_row leaf16_18_7 high18 18 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_18_8 : leaf16_18_8.compact = true := by decide +kernel
theorem rootleaf16_18_8 : leaf16_18_8.inRoots := high_row leaf16_18_8 high18 18 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_18_9 : leaf16_18_9.compact = true := by decide +kernel
theorem rootleaf16_18_9 : leaf16_18_9.inRoots := high_row leaf16_18_9 high18 18 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_18_10 : leaf16_18_10.compact = true := by decide +kernel
theorem rootleaf16_18_10 : leaf16_18_10.inRoots := high_row leaf16_18_10 high18 18 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_18_11 : leaf16_18_11.compact = true := by decide +kernel
theorem rootleaf16_18_11 : leaf16_18_11.inRoots := high_row leaf16_18_11 high18 18 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_18_12 : leaf16_18_12.compact = true := by decide +kernel
theorem rootleaf16_18_12 : leaf16_18_12.inRoots := high_row leaf16_18_12 high18 18 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_18_13 : leaf16_18_13.compact = true := by decide +kernel
theorem rootleaf16_18_13 : leaf16_18_13.inRoots := high_row leaf16_18_13 high18 18 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_18_14 : leaf16_18_14.compact = true := by decide +kernel
theorem rootleaf16_18_14 : leaf16_18_14.inRoots := high_row leaf16_18_14 high18 18 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_18_15 : leaf16_18_15.compact = true := by decide +kernel
theorem rootleaf16_18_15 : leaf16_18_15.inRoots := high_row leaf16_18_15 high18 18 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_18 : tier16_18.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_18_0,coverleaf16_18_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_18_2,coverleaf16_18_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_18_4,coverleaf16_18_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_18_6,coverleaf16_18_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_18_8,coverleaf16_18_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_18_10,coverleaf16_18_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_18_12,coverleaf16_18_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_18_14,coverleaf16_18_15⟩)⟩)⟩)⟩)
theorem rooted16_18 : tier16_18.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_18_0 rootleaf16_18_1) (Bank.branchRoots rootleaf16_18_2 rootleaf16_18_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_18_4 rootleaf16_18_5) (Bank.branchRoots rootleaf16_18_6 rootleaf16_18_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_18_8 rootleaf16_18_9) (Bank.branchRoots rootleaf16_18_10 rootleaf16_18_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_18_12 rootleaf16_18_13) (Bank.branchRoots rootleaf16_18_14 rootleaf16_18_15))))
end T17.Maps.Layers
