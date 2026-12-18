import T17.MapSection16_057
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_57_0 : leaf16_57_0.compact = true := by decide +kernel
theorem rootleaf16_57_0 : leaf16_57_0.inRoots := high_row leaf16_57_0 high57 57 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_57_1 : leaf16_57_1.compact = true := by decide +kernel
theorem rootleaf16_57_1 : leaf16_57_1.inRoots := high_row leaf16_57_1 high57 57 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_57_2 : leaf16_57_2.compact = true := by decide +kernel
theorem rootleaf16_57_2 : leaf16_57_2.inRoots := high_row leaf16_57_2 high57 57 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_57_3 : leaf16_57_3.compact = true := by decide +kernel
theorem rootleaf16_57_3 : leaf16_57_3.inRoots := high_row leaf16_57_3 high57 57 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_57_4 : leaf16_57_4.compact = true := by decide +kernel
theorem rootleaf16_57_4 : leaf16_57_4.inRoots := high_row leaf16_57_4 high57 57 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_57_5 : leaf16_57_5.compact = true := by decide +kernel
theorem rootleaf16_57_5 : leaf16_57_5.inRoots := high_row leaf16_57_5 high57 57 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_57_6 : leaf16_57_6.compact = true := by decide +kernel
theorem rootleaf16_57_6 : leaf16_57_6.inRoots := high_row leaf16_57_6 high57 57 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_57_7 : leaf16_57_7.compact = true := by decide +kernel
theorem rootleaf16_57_7 : leaf16_57_7.inRoots := high_row leaf16_57_7 high57 57 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_57_8 : leaf16_57_8.compact = true := by decide +kernel
theorem rootleaf16_57_8 : leaf16_57_8.inRoots := high_row leaf16_57_8 high57 57 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_57_9 : leaf16_57_9.compact = true := by decide +kernel
theorem rootleaf16_57_9 : leaf16_57_9.inRoots := high_row leaf16_57_9 high57 57 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_57_10 : leaf16_57_10.compact = true := by decide +kernel
theorem rootleaf16_57_10 : leaf16_57_10.inRoots := high_row leaf16_57_10 high57 57 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_57_11 : leaf16_57_11.compact = true := by decide +kernel
theorem rootleaf16_57_11 : leaf16_57_11.inRoots := high_row leaf16_57_11 high57 57 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_57_12 : leaf16_57_12.compact = true := by decide +kernel
theorem rootleaf16_57_12 : leaf16_57_12.inRoots := high_row leaf16_57_12 high57 57 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_57_13 : leaf16_57_13.compact = true := by decide +kernel
theorem rootleaf16_57_13 : leaf16_57_13.inRoots := high_row leaf16_57_13 high57 57 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_57_14 : leaf16_57_14.compact = true := by decide +kernel
theorem rootleaf16_57_14 : leaf16_57_14.inRoots := high_row leaf16_57_14 high57 57 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_57_15 : leaf16_57_15.compact = true := by decide +kernel
theorem rootleaf16_57_15 : leaf16_57_15.inRoots := high_row leaf16_57_15 high57 57 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_57 : tier16_57.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_57_0,coverleaf16_57_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_57_2,coverleaf16_57_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_57_4,coverleaf16_57_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_57_6,coverleaf16_57_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_57_8,coverleaf16_57_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_57_10,coverleaf16_57_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_57_12,coverleaf16_57_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_57_14,coverleaf16_57_15⟩)⟩)⟩)⟩)
theorem rooted16_57 : tier16_57.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_57_0 rootleaf16_57_1) (Bank.branchRoots rootleaf16_57_2 rootleaf16_57_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_57_4 rootleaf16_57_5) (Bank.branchRoots rootleaf16_57_6 rootleaf16_57_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_57_8 rootleaf16_57_9) (Bank.branchRoots rootleaf16_57_10 rootleaf16_57_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_57_12 rootleaf16_57_13) (Bank.branchRoots rootleaf16_57_14 rootleaf16_57_15))))
end T17.Maps.Layers
