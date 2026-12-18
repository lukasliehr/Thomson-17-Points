import T17.MapSection16_049
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_49_0 : leaf16_49_0.compact = true := by decide +kernel
theorem rootleaf16_49_0 : leaf16_49_0.inRoots := high_row leaf16_49_0 high49 49 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_49_1 : leaf16_49_1.compact = true := by decide +kernel
theorem rootleaf16_49_1 : leaf16_49_1.inRoots := high_row leaf16_49_1 high49 49 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_49_2 : leaf16_49_2.compact = true := by decide +kernel
theorem rootleaf16_49_2 : leaf16_49_2.inRoots := high_row leaf16_49_2 high49 49 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_49_3 : leaf16_49_3.compact = true := by decide +kernel
theorem rootleaf16_49_3 : leaf16_49_3.inRoots := high_row leaf16_49_3 high49 49 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_49_4 : leaf16_49_4.compact = true := by decide +kernel
theorem rootleaf16_49_4 : leaf16_49_4.inRoots := high_row leaf16_49_4 high49 49 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_49_5 : leaf16_49_5.compact = true := by decide +kernel
theorem rootleaf16_49_5 : leaf16_49_5.inRoots := high_row leaf16_49_5 high49 49 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_49_6 : leaf16_49_6.compact = true := by decide +kernel
theorem rootleaf16_49_6 : leaf16_49_6.inRoots := high_row leaf16_49_6 high49 49 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_49_7 : leaf16_49_7.compact = true := by decide +kernel
theorem rootleaf16_49_7 : leaf16_49_7.inRoots := high_row leaf16_49_7 high49 49 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_49_8 : leaf16_49_8.compact = true := by decide +kernel
theorem rootleaf16_49_8 : leaf16_49_8.inRoots := high_row leaf16_49_8 high49 49 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_49_9 : leaf16_49_9.compact = true := by decide +kernel
theorem rootleaf16_49_9 : leaf16_49_9.inRoots := high_row leaf16_49_9 high49 49 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_49_10 : leaf16_49_10.compact = true := by decide +kernel
theorem rootleaf16_49_10 : leaf16_49_10.inRoots := high_row leaf16_49_10 high49 49 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_49_11 : leaf16_49_11.compact = true := by decide +kernel
theorem rootleaf16_49_11 : leaf16_49_11.inRoots := high_row leaf16_49_11 high49 49 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_49_12 : leaf16_49_12.compact = true := by decide +kernel
theorem rootleaf16_49_12 : leaf16_49_12.inRoots := high_row leaf16_49_12 high49 49 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_49_13 : leaf16_49_13.compact = true := by decide +kernel
theorem rootleaf16_49_13 : leaf16_49_13.inRoots := high_row leaf16_49_13 high49 49 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_49_14 : leaf16_49_14.compact = true := by decide +kernel
theorem rootleaf16_49_14 : leaf16_49_14.inRoots := high_row leaf16_49_14 high49 49 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_49_15 : leaf16_49_15.compact = true := by decide +kernel
theorem rootleaf16_49_15 : leaf16_49_15.inRoots := high_row leaf16_49_15 high49 49 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_49 : tier16_49.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_49_0,coverleaf16_49_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_49_2,coverleaf16_49_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_49_4,coverleaf16_49_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_49_6,coverleaf16_49_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_49_8,coverleaf16_49_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_49_10,coverleaf16_49_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_49_12,coverleaf16_49_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_49_14,coverleaf16_49_15⟩)⟩)⟩)⟩)
theorem rooted16_49 : tier16_49.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_49_0 rootleaf16_49_1) (Bank.branchRoots rootleaf16_49_2 rootleaf16_49_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_49_4 rootleaf16_49_5) (Bank.branchRoots rootleaf16_49_6 rootleaf16_49_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_49_8 rootleaf16_49_9) (Bank.branchRoots rootleaf16_49_10 rootleaf16_49_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_49_12 rootleaf16_49_13) (Bank.branchRoots rootleaf16_49_14 rootleaf16_49_15))))
end T17.Maps.Layers
