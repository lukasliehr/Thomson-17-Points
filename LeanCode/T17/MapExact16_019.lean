import T17.MapSection16_019
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_19_0 : leaf16_19_0.compact = true := by decide +kernel
theorem rootleaf16_19_0 : leaf16_19_0.inRoots := high_row leaf16_19_0 high19 19 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_19_1 : leaf16_19_1.compact = true := by decide +kernel
theorem rootleaf16_19_1 : leaf16_19_1.inRoots := high_row leaf16_19_1 high19 19 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_19_2 : leaf16_19_2.compact = true := by decide +kernel
theorem rootleaf16_19_2 : leaf16_19_2.inRoots := high_row leaf16_19_2 high19 19 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_19_3 : leaf16_19_3.compact = true := by decide +kernel
theorem rootleaf16_19_3 : leaf16_19_3.inRoots := high_row leaf16_19_3 high19 19 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_19_4 : leaf16_19_4.compact = true := by decide +kernel
theorem rootleaf16_19_4 : leaf16_19_4.inRoots := high_row leaf16_19_4 high19 19 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_19_5 : leaf16_19_5.compact = true := by decide +kernel
theorem rootleaf16_19_5 : leaf16_19_5.inRoots := high_row leaf16_19_5 high19 19 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_19_6 : leaf16_19_6.compact = true := by decide +kernel
theorem rootleaf16_19_6 : leaf16_19_6.inRoots := high_row leaf16_19_6 high19 19 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_19_7 : leaf16_19_7.compact = true := by decide +kernel
theorem rootleaf16_19_7 : leaf16_19_7.inRoots := high_row leaf16_19_7 high19 19 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_19_8 : leaf16_19_8.compact = true := by decide +kernel
theorem rootleaf16_19_8 : leaf16_19_8.inRoots := high_row leaf16_19_8 high19 19 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_19_9 : leaf16_19_9.compact = true := by decide +kernel
theorem rootleaf16_19_9 : leaf16_19_9.inRoots := high_row leaf16_19_9 high19 19 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_19_10 : leaf16_19_10.compact = true := by decide +kernel
theorem rootleaf16_19_10 : leaf16_19_10.inRoots := high_row leaf16_19_10 high19 19 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_19_11 : leaf16_19_11.compact = true := by decide +kernel
theorem rootleaf16_19_11 : leaf16_19_11.inRoots := high_row leaf16_19_11 high19 19 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_19_12 : leaf16_19_12.compact = true := by decide +kernel
theorem rootleaf16_19_12 : leaf16_19_12.inRoots := high_row leaf16_19_12 high19 19 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_19_13 : leaf16_19_13.compact = true := by decide +kernel
theorem rootleaf16_19_13 : leaf16_19_13.inRoots := high_row leaf16_19_13 high19 19 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_19_14 : leaf16_19_14.compact = true := by decide +kernel
theorem rootleaf16_19_14 : leaf16_19_14.inRoots := high_row leaf16_19_14 high19 19 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_19_15 : leaf16_19_15.compact = true := by decide +kernel
theorem rootleaf16_19_15 : leaf16_19_15.inRoots := high_row leaf16_19_15 high19 19 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_19 : tier16_19.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_19_0,coverleaf16_19_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_19_2,coverleaf16_19_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_19_4,coverleaf16_19_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_19_6,coverleaf16_19_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_19_8,coverleaf16_19_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_19_10,coverleaf16_19_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_19_12,coverleaf16_19_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_19_14,coverleaf16_19_15⟩)⟩)⟩)⟩)
theorem rooted16_19 : tier16_19.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_19_0 rootleaf16_19_1) (Bank.branchRoots rootleaf16_19_2 rootleaf16_19_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_19_4 rootleaf16_19_5) (Bank.branchRoots rootleaf16_19_6 rootleaf16_19_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_19_8 rootleaf16_19_9) (Bank.branchRoots rootleaf16_19_10 rootleaf16_19_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_19_12 rootleaf16_19_13) (Bank.branchRoots rootleaf16_19_14 rootleaf16_19_15))))
end T17.Maps.Layers
