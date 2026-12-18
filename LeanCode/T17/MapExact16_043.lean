import T17.MapSection16_043
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_43_0 : leaf16_43_0.compact = true := by decide +kernel
theorem rootleaf16_43_0 : leaf16_43_0.inRoots := high_row leaf16_43_0 high43 43 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_43_1 : leaf16_43_1.compact = true := by decide +kernel
theorem rootleaf16_43_1 : leaf16_43_1.inRoots := high_row leaf16_43_1 high43 43 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_43_2 : leaf16_43_2.compact = true := by decide +kernel
theorem rootleaf16_43_2 : leaf16_43_2.inRoots := high_row leaf16_43_2 high43 43 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_43_3 : leaf16_43_3.compact = true := by decide +kernel
theorem rootleaf16_43_3 : leaf16_43_3.inRoots := high_row leaf16_43_3 high43 43 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_43_4 : leaf16_43_4.compact = true := by decide +kernel
theorem rootleaf16_43_4 : leaf16_43_4.inRoots := high_row leaf16_43_4 high43 43 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_43_5 : leaf16_43_5.compact = true := by decide +kernel
theorem rootleaf16_43_5 : leaf16_43_5.inRoots := high_row leaf16_43_5 high43 43 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_43_6 : leaf16_43_6.compact = true := by decide +kernel
theorem rootleaf16_43_6 : leaf16_43_6.inRoots := high_row leaf16_43_6 high43 43 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_43_7 : leaf16_43_7.compact = true := by decide +kernel
theorem rootleaf16_43_7 : leaf16_43_7.inRoots := high_row leaf16_43_7 high43 43 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_43_8 : leaf16_43_8.compact = true := by decide +kernel
theorem rootleaf16_43_8 : leaf16_43_8.inRoots := high_row leaf16_43_8 high43 43 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_43_9 : leaf16_43_9.compact = true := by decide +kernel
theorem rootleaf16_43_9 : leaf16_43_9.inRoots := high_row leaf16_43_9 high43 43 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_43_10 : leaf16_43_10.compact = true := by decide +kernel
theorem rootleaf16_43_10 : leaf16_43_10.inRoots := high_row leaf16_43_10 high43 43 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_43_11 : leaf16_43_11.compact = true := by decide +kernel
theorem rootleaf16_43_11 : leaf16_43_11.inRoots := high_row leaf16_43_11 high43 43 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_43_12 : leaf16_43_12.compact = true := by decide +kernel
theorem rootleaf16_43_12 : leaf16_43_12.inRoots := high_row leaf16_43_12 high43 43 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_43_13 : leaf16_43_13.compact = true := by decide +kernel
theorem rootleaf16_43_13 : leaf16_43_13.inRoots := high_row leaf16_43_13 high43 43 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_43_14 : leaf16_43_14.compact = true := by decide +kernel
theorem rootleaf16_43_14 : leaf16_43_14.inRoots := high_row leaf16_43_14 high43 43 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_43_15 : leaf16_43_15.compact = true := by decide +kernel
theorem rootleaf16_43_15 : leaf16_43_15.inRoots := high_row leaf16_43_15 high43 43 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_43 : tier16_43.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_43_0,coverleaf16_43_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_43_2,coverleaf16_43_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_43_4,coverleaf16_43_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_43_6,coverleaf16_43_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_43_8,coverleaf16_43_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_43_10,coverleaf16_43_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_43_12,coverleaf16_43_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_43_14,coverleaf16_43_15⟩)⟩)⟩)⟩)
theorem rooted16_43 : tier16_43.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_43_0 rootleaf16_43_1) (Bank.branchRoots rootleaf16_43_2 rootleaf16_43_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_43_4 rootleaf16_43_5) (Bank.branchRoots rootleaf16_43_6 rootleaf16_43_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_43_8 rootleaf16_43_9) (Bank.branchRoots rootleaf16_43_10 rootleaf16_43_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_43_12 rootleaf16_43_13) (Bank.branchRoots rootleaf16_43_14 rootleaf16_43_15))))
end T17.Maps.Layers
