import T17.MapSection16_007
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_7_0 : leaf16_7_0.compact = true := by decide +kernel
theorem rootleaf16_7_0 : leaf16_7_0.inRoots := high_row leaf16_7_0 high7 7 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_7_1 : leaf16_7_1.compact = true := by decide +kernel
theorem rootleaf16_7_1 : leaf16_7_1.inRoots := high_row leaf16_7_1 high7 7 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_7_2 : leaf16_7_2.compact = true := by decide +kernel
theorem rootleaf16_7_2 : leaf16_7_2.inRoots := high_row leaf16_7_2 high7 7 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_7_3 : leaf16_7_3.compact = true := by decide +kernel
theorem rootleaf16_7_3 : leaf16_7_3.inRoots := high_row leaf16_7_3 high7 7 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_7_4 : leaf16_7_4.compact = true := by decide +kernel
theorem rootleaf16_7_4 : leaf16_7_4.inRoots := high_row leaf16_7_4 high7 7 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_7_5 : leaf16_7_5.compact = true := by decide +kernel
theorem rootleaf16_7_5 : leaf16_7_5.inRoots := high_row leaf16_7_5 high7 7 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_7_6 : leaf16_7_6.compact = true := by decide +kernel
theorem rootleaf16_7_6 : leaf16_7_6.inRoots := high_row leaf16_7_6 high7 7 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_7_7 : leaf16_7_7.compact = true := by decide +kernel
theorem rootleaf16_7_7 : leaf16_7_7.inRoots := high_row leaf16_7_7 high7 7 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_7_8 : leaf16_7_8.compact = true := by decide +kernel
theorem rootleaf16_7_8 : leaf16_7_8.inRoots := high_row leaf16_7_8 high7 7 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_7_9 : leaf16_7_9.compact = true := by decide +kernel
theorem rootleaf16_7_9 : leaf16_7_9.inRoots := high_row leaf16_7_9 high7 7 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_7_10 : leaf16_7_10.compact = true := by decide +kernel
theorem rootleaf16_7_10 : leaf16_7_10.inRoots := high_row leaf16_7_10 high7 7 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_7_11 : leaf16_7_11.compact = true := by decide +kernel
theorem rootleaf16_7_11 : leaf16_7_11.inRoots := high_row leaf16_7_11 high7 7 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_7_12 : leaf16_7_12.compact = true := by decide +kernel
theorem rootleaf16_7_12 : leaf16_7_12.inRoots := high_row leaf16_7_12 high7 7 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_7_13 : leaf16_7_13.compact = true := by decide +kernel
theorem rootleaf16_7_13 : leaf16_7_13.inRoots := high_row leaf16_7_13 high7 7 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_7_14 : leaf16_7_14.compact = true := by decide +kernel
theorem rootleaf16_7_14 : leaf16_7_14.inRoots := high_row leaf16_7_14 high7 7 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_7_15 : leaf16_7_15.compact = true := by decide +kernel
theorem rootleaf16_7_15 : leaf16_7_15.inRoots := high_row leaf16_7_15 high7 7 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_7 : tier16_7.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_7_0,coverleaf16_7_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_7_2,coverleaf16_7_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_7_4,coverleaf16_7_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_7_6,coverleaf16_7_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_7_8,coverleaf16_7_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_7_10,coverleaf16_7_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_7_12,coverleaf16_7_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_7_14,coverleaf16_7_15⟩)⟩)⟩)⟩)
theorem rooted16_7 : tier16_7.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_7_0 rootleaf16_7_1) (Bank.branchRoots rootleaf16_7_2 rootleaf16_7_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_7_4 rootleaf16_7_5) (Bank.branchRoots rootleaf16_7_6 rootleaf16_7_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_7_8 rootleaf16_7_9) (Bank.branchRoots rootleaf16_7_10 rootleaf16_7_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_7_12 rootleaf16_7_13) (Bank.branchRoots rootleaf16_7_14 rootleaf16_7_15))))
end T17.Maps.Layers
