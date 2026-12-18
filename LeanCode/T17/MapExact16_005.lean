import T17.MapSection16_005
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_5_0 : leaf16_5_0.compact = true := by decide +kernel
theorem rootleaf16_5_0 : leaf16_5_0.inRoots := high_row leaf16_5_0 high5 5 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_5_1 : leaf16_5_1.compact = true := by decide +kernel
theorem rootleaf16_5_1 : leaf16_5_1.inRoots := high_row leaf16_5_1 high5 5 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_5_2 : leaf16_5_2.compact = true := by decide +kernel
theorem rootleaf16_5_2 : leaf16_5_2.inRoots := high_row leaf16_5_2 high5 5 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_5_3 : leaf16_5_3.compact = true := by decide +kernel
theorem rootleaf16_5_3 : leaf16_5_3.inRoots := high_row leaf16_5_3 high5 5 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_5_4 : leaf16_5_4.compact = true := by decide +kernel
theorem rootleaf16_5_4 : leaf16_5_4.inRoots := high_row leaf16_5_4 high5 5 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_5_5 : leaf16_5_5.compact = true := by decide +kernel
theorem rootleaf16_5_5 : leaf16_5_5.inRoots := high_row leaf16_5_5 high5 5 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_5_6 : leaf16_5_6.compact = true := by decide +kernel
theorem rootleaf16_5_6 : leaf16_5_6.inRoots := high_row leaf16_5_6 high5 5 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_5_7 : leaf16_5_7.compact = true := by decide +kernel
theorem rootleaf16_5_7 : leaf16_5_7.inRoots := high_row leaf16_5_7 high5 5 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_5_8 : leaf16_5_8.compact = true := by decide +kernel
theorem rootleaf16_5_8 : leaf16_5_8.inRoots := high_row leaf16_5_8 high5 5 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_5_9 : leaf16_5_9.compact = true := by decide +kernel
theorem rootleaf16_5_9 : leaf16_5_9.inRoots := high_row leaf16_5_9 high5 5 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_5_10 : leaf16_5_10.compact = true := by decide +kernel
theorem rootleaf16_5_10 : leaf16_5_10.inRoots := high_row leaf16_5_10 high5 5 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_5_11 : leaf16_5_11.compact = true := by decide +kernel
theorem rootleaf16_5_11 : leaf16_5_11.inRoots := high_row leaf16_5_11 high5 5 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_5_12 : leaf16_5_12.compact = true := by decide +kernel
theorem rootleaf16_5_12 : leaf16_5_12.inRoots := high_row leaf16_5_12 high5 5 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_5_13 : leaf16_5_13.compact = true := by decide +kernel
theorem rootleaf16_5_13 : leaf16_5_13.inRoots := high_row leaf16_5_13 high5 5 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_5_14 : leaf16_5_14.compact = true := by decide +kernel
theorem rootleaf16_5_14 : leaf16_5_14.inRoots := high_row leaf16_5_14 high5 5 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_5_15 : leaf16_5_15.compact = true := by decide +kernel
theorem rootleaf16_5_15 : leaf16_5_15.inRoots := high_row leaf16_5_15 high5 5 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_5 : tier16_5.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_5_0,coverleaf16_5_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_5_2,coverleaf16_5_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_5_4,coverleaf16_5_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_5_6,coverleaf16_5_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_5_8,coverleaf16_5_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_5_10,coverleaf16_5_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_5_12,coverleaf16_5_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_5_14,coverleaf16_5_15⟩)⟩)⟩)⟩)
theorem rooted16_5 : tier16_5.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_5_0 rootleaf16_5_1) (Bank.branchRoots rootleaf16_5_2 rootleaf16_5_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_5_4 rootleaf16_5_5) (Bank.branchRoots rootleaf16_5_6 rootleaf16_5_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_5_8 rootleaf16_5_9) (Bank.branchRoots rootleaf16_5_10 rootleaf16_5_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_5_12 rootleaf16_5_13) (Bank.branchRoots rootleaf16_5_14 rootleaf16_5_15))))
end T17.Maps.Layers
