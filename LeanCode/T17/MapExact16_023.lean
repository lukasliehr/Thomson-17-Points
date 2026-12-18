import T17.MapSection16_023
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_23_0 : leaf16_23_0.compact = true := by decide +kernel
theorem rootleaf16_23_0 : leaf16_23_0.inRoots := high_row leaf16_23_0 high23 23 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_23_1 : leaf16_23_1.compact = true := by decide +kernel
theorem rootleaf16_23_1 : leaf16_23_1.inRoots := high_row leaf16_23_1 high23 23 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_23_2 : leaf16_23_2.compact = true := by decide +kernel
theorem rootleaf16_23_2 : leaf16_23_2.inRoots := high_row leaf16_23_2 high23 23 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_23_3 : leaf16_23_3.compact = true := by decide +kernel
theorem rootleaf16_23_3 : leaf16_23_3.inRoots := high_row leaf16_23_3 high23 23 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_23_4 : leaf16_23_4.compact = true := by decide +kernel
theorem rootleaf16_23_4 : leaf16_23_4.inRoots := high_row leaf16_23_4 high23 23 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_23_5 : leaf16_23_5.compact = true := by decide +kernel
theorem rootleaf16_23_5 : leaf16_23_5.inRoots := high_row leaf16_23_5 high23 23 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_23_6 : leaf16_23_6.compact = true := by decide +kernel
theorem rootleaf16_23_6 : leaf16_23_6.inRoots := high_row leaf16_23_6 high23 23 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_23_7 : leaf16_23_7.compact = true := by decide +kernel
theorem rootleaf16_23_7 : leaf16_23_7.inRoots := high_row leaf16_23_7 high23 23 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_23_8 : leaf16_23_8.compact = true := by decide +kernel
theorem rootleaf16_23_8 : leaf16_23_8.inRoots := high_row leaf16_23_8 high23 23 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_23_9 : leaf16_23_9.compact = true := by decide +kernel
theorem rootleaf16_23_9 : leaf16_23_9.inRoots := high_row leaf16_23_9 high23 23 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_23_10 : leaf16_23_10.compact = true := by decide +kernel
theorem rootleaf16_23_10 : leaf16_23_10.inRoots := high_row leaf16_23_10 high23 23 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_23_11 : leaf16_23_11.compact = true := by decide +kernel
theorem rootleaf16_23_11 : leaf16_23_11.inRoots := high_row leaf16_23_11 high23 23 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_23_12 : leaf16_23_12.compact = true := by decide +kernel
theorem rootleaf16_23_12 : leaf16_23_12.inRoots := high_row leaf16_23_12 high23 23 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_23_13 : leaf16_23_13.compact = true := by decide +kernel
theorem rootleaf16_23_13 : leaf16_23_13.inRoots := high_row leaf16_23_13 high23 23 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_23_14 : leaf16_23_14.compact = true := by decide +kernel
theorem rootleaf16_23_14 : leaf16_23_14.inRoots := high_row leaf16_23_14 high23 23 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_23_15 : leaf16_23_15.compact = true := by decide +kernel
theorem rootleaf16_23_15 : leaf16_23_15.inRoots := high_row leaf16_23_15 high23 23 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_23 : tier16_23.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_23_0,coverleaf16_23_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_23_2,coverleaf16_23_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_23_4,coverleaf16_23_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_23_6,coverleaf16_23_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_23_8,coverleaf16_23_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_23_10,coverleaf16_23_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_23_12,coverleaf16_23_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_23_14,coverleaf16_23_15⟩)⟩)⟩)⟩)
theorem rooted16_23 : tier16_23.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_23_0 rootleaf16_23_1) (Bank.branchRoots rootleaf16_23_2 rootleaf16_23_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_23_4 rootleaf16_23_5) (Bank.branchRoots rootleaf16_23_6 rootleaf16_23_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_23_8 rootleaf16_23_9) (Bank.branchRoots rootleaf16_23_10 rootleaf16_23_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_23_12 rootleaf16_23_13) (Bank.branchRoots rootleaf16_23_14 rootleaf16_23_15))))
end T17.Maps.Layers
