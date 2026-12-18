import T17.MapSection16_016
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_16_0 : leaf16_16_0.compact = true := by decide +kernel
theorem rootleaf16_16_0 : leaf16_16_0.inRoots := high_row leaf16_16_0 high16 16 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_16_1 : leaf16_16_1.compact = true := by decide +kernel
theorem rootleaf16_16_1 : leaf16_16_1.inRoots := high_row leaf16_16_1 high16 16 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_16_2 : leaf16_16_2.compact = true := by decide +kernel
theorem rootleaf16_16_2 : leaf16_16_2.inRoots := high_row leaf16_16_2 high16 16 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_16_3 : leaf16_16_3.compact = true := by decide +kernel
theorem rootleaf16_16_3 : leaf16_16_3.inRoots := high_row leaf16_16_3 high16 16 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_16_4 : leaf16_16_4.compact = true := by decide +kernel
theorem rootleaf16_16_4 : leaf16_16_4.inRoots := high_row leaf16_16_4 high16 16 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_16_5 : leaf16_16_5.compact = true := by decide +kernel
theorem rootleaf16_16_5 : leaf16_16_5.inRoots := high_row leaf16_16_5 high16 16 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_16_6 : leaf16_16_6.compact = true := by decide +kernel
theorem rootleaf16_16_6 : leaf16_16_6.inRoots := high_row leaf16_16_6 high16 16 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_16_7 : leaf16_16_7.compact = true := by decide +kernel
theorem rootleaf16_16_7 : leaf16_16_7.inRoots := high_row leaf16_16_7 high16 16 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_16_8 : leaf16_16_8.compact = true := by decide +kernel
theorem rootleaf16_16_8 : leaf16_16_8.inRoots := high_row leaf16_16_8 high16 16 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_16_9 : leaf16_16_9.compact = true := by decide +kernel
theorem rootleaf16_16_9 : leaf16_16_9.inRoots := high_row leaf16_16_9 high16 16 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_16_10 : leaf16_16_10.compact = true := by decide +kernel
theorem rootleaf16_16_10 : leaf16_16_10.inRoots := high_row leaf16_16_10 high16 16 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_16_11 : leaf16_16_11.compact = true := by decide +kernel
theorem rootleaf16_16_11 : leaf16_16_11.inRoots := high_row leaf16_16_11 high16 16 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_16_12 : leaf16_16_12.compact = true := by decide +kernel
theorem rootleaf16_16_12 : leaf16_16_12.inRoots := high_row leaf16_16_12 high16 16 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_16_13 : leaf16_16_13.compact = true := by decide +kernel
theorem rootleaf16_16_13 : leaf16_16_13.inRoots := high_row leaf16_16_13 high16 16 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_16_14 : leaf16_16_14.compact = true := by decide +kernel
theorem rootleaf16_16_14 : leaf16_16_14.inRoots := high_row leaf16_16_14 high16 16 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_16_15 : leaf16_16_15.compact = true := by decide +kernel
theorem rootleaf16_16_15 : leaf16_16_15.inRoots := high_row leaf16_16_15 high16 16 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_16 : tier16_16.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_16_0,coverleaf16_16_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_16_2,coverleaf16_16_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_16_4,coverleaf16_16_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_16_6,coverleaf16_16_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_16_8,coverleaf16_16_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_16_10,coverleaf16_16_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_16_12,coverleaf16_16_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_16_14,coverleaf16_16_15⟩)⟩)⟩)⟩)
theorem rooted16_16 : tier16_16.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_16_0 rootleaf16_16_1) (Bank.branchRoots rootleaf16_16_2 rootleaf16_16_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_16_4 rootleaf16_16_5) (Bank.branchRoots rootleaf16_16_6 rootleaf16_16_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_16_8 rootleaf16_16_9) (Bank.branchRoots rootleaf16_16_10 rootleaf16_16_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_16_12 rootleaf16_16_13) (Bank.branchRoots rootleaf16_16_14 rootleaf16_16_15))))
end T17.Maps.Layers
