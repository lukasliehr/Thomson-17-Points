import T17.MapSection16_026
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_26_0 : leaf16_26_0.compact = true := by decide +kernel
theorem rootleaf16_26_0 : leaf16_26_0.inRoots := high_row leaf16_26_0 high26 26 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_26_1 : leaf16_26_1.compact = true := by decide +kernel
theorem rootleaf16_26_1 : leaf16_26_1.inRoots := high_row leaf16_26_1 high26 26 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_26_2 : leaf16_26_2.compact = true := by decide +kernel
theorem rootleaf16_26_2 : leaf16_26_2.inRoots := high_row leaf16_26_2 high26 26 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_26_3 : leaf16_26_3.compact = true := by decide +kernel
theorem rootleaf16_26_3 : leaf16_26_3.inRoots := high_row leaf16_26_3 high26 26 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_26_4 : leaf16_26_4.compact = true := by decide +kernel
theorem rootleaf16_26_4 : leaf16_26_4.inRoots := high_row leaf16_26_4 high26 26 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_26_5 : leaf16_26_5.compact = true := by decide +kernel
theorem rootleaf16_26_5 : leaf16_26_5.inRoots := high_row leaf16_26_5 high26 26 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_26_6 : leaf16_26_6.compact = true := by decide +kernel
theorem rootleaf16_26_6 : leaf16_26_6.inRoots := high_row leaf16_26_6 high26 26 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_26_7 : leaf16_26_7.compact = true := by decide +kernel
theorem rootleaf16_26_7 : leaf16_26_7.inRoots := high_row leaf16_26_7 high26 26 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_26_8 : leaf16_26_8.compact = true := by decide +kernel
theorem rootleaf16_26_8 : leaf16_26_8.inRoots := high_row leaf16_26_8 high26 26 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_26_9 : leaf16_26_9.compact = true := by decide +kernel
theorem rootleaf16_26_9 : leaf16_26_9.inRoots := high_row leaf16_26_9 high26 26 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_26_10 : leaf16_26_10.compact = true := by decide +kernel
theorem rootleaf16_26_10 : leaf16_26_10.inRoots := high_row leaf16_26_10 high26 26 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_26_11 : leaf16_26_11.compact = true := by decide +kernel
theorem rootleaf16_26_11 : leaf16_26_11.inRoots := high_row leaf16_26_11 high26 26 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_26_12 : leaf16_26_12.compact = true := by decide +kernel
theorem rootleaf16_26_12 : leaf16_26_12.inRoots := high_row leaf16_26_12 high26 26 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_26_13 : leaf16_26_13.compact = true := by decide +kernel
theorem rootleaf16_26_13 : leaf16_26_13.inRoots := high_row leaf16_26_13 high26 26 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_26_14 : leaf16_26_14.compact = true := by decide +kernel
theorem rootleaf16_26_14 : leaf16_26_14.inRoots := high_row leaf16_26_14 high26 26 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_26_15 : leaf16_26_15.compact = true := by decide +kernel
theorem rootleaf16_26_15 : leaf16_26_15.inRoots := high_row leaf16_26_15 high26 26 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_26 : tier16_26.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_26_0,coverleaf16_26_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_26_2,coverleaf16_26_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_26_4,coverleaf16_26_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_26_6,coverleaf16_26_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_26_8,coverleaf16_26_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_26_10,coverleaf16_26_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_26_12,coverleaf16_26_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_26_14,coverleaf16_26_15⟩)⟩)⟩)⟩)
theorem rooted16_26 : tier16_26.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_26_0 rootleaf16_26_1) (Bank.branchRoots rootleaf16_26_2 rootleaf16_26_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_26_4 rootleaf16_26_5) (Bank.branchRoots rootleaf16_26_6 rootleaf16_26_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_26_8 rootleaf16_26_9) (Bank.branchRoots rootleaf16_26_10 rootleaf16_26_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_26_12 rootleaf16_26_13) (Bank.branchRoots rootleaf16_26_14 rootleaf16_26_15))))
end T17.Maps.Layers
