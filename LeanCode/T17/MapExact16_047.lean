import T17.MapSection16_047
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_47_0 : leaf16_47_0.compact = true := by decide +kernel
theorem rootleaf16_47_0 : leaf16_47_0.inRoots := high_row leaf16_47_0 high47 47 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_47_1 : leaf16_47_1.compact = true := by decide +kernel
theorem rootleaf16_47_1 : leaf16_47_1.inRoots := high_row leaf16_47_1 high47 47 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_47_2 : leaf16_47_2.compact = true := by decide +kernel
theorem rootleaf16_47_2 : leaf16_47_2.inRoots := high_row leaf16_47_2 high47 47 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_47_3 : leaf16_47_3.compact = true := by decide +kernel
theorem rootleaf16_47_3 : leaf16_47_3.inRoots := high_row leaf16_47_3 high47 47 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_47_4 : leaf16_47_4.compact = true := by decide +kernel
theorem rootleaf16_47_4 : leaf16_47_4.inRoots := high_row leaf16_47_4 high47 47 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_47_5 : leaf16_47_5.compact = true := by decide +kernel
theorem rootleaf16_47_5 : leaf16_47_5.inRoots := high_row leaf16_47_5 high47 47 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_47_6 : leaf16_47_6.compact = true := by decide +kernel
theorem rootleaf16_47_6 : leaf16_47_6.inRoots := high_row leaf16_47_6 high47 47 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_47_7 : leaf16_47_7.compact = true := by decide +kernel
theorem rootleaf16_47_7 : leaf16_47_7.inRoots := high_row leaf16_47_7 high47 47 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_47_8 : leaf16_47_8.compact = true := by decide +kernel
theorem rootleaf16_47_8 : leaf16_47_8.inRoots := high_row leaf16_47_8 high47 47 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_47_9 : leaf16_47_9.compact = true := by decide +kernel
theorem rootleaf16_47_9 : leaf16_47_9.inRoots := high_row leaf16_47_9 high47 47 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_47_10 : leaf16_47_10.compact = true := by decide +kernel
theorem rootleaf16_47_10 : leaf16_47_10.inRoots := high_row leaf16_47_10 high47 47 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_47_11 : leaf16_47_11.compact = true := by decide +kernel
theorem rootleaf16_47_11 : leaf16_47_11.inRoots := high_row leaf16_47_11 high47 47 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_47_12 : leaf16_47_12.compact = true := by decide +kernel
theorem rootleaf16_47_12 : leaf16_47_12.inRoots := high_row leaf16_47_12 high47 47 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_47_13 : leaf16_47_13.compact = true := by decide +kernel
theorem rootleaf16_47_13 : leaf16_47_13.inRoots := high_row leaf16_47_13 high47 47 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_47_14 : leaf16_47_14.compact = true := by decide +kernel
theorem rootleaf16_47_14 : leaf16_47_14.inRoots := high_row leaf16_47_14 high47 47 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_47_15 : leaf16_47_15.compact = true := by decide +kernel
theorem rootleaf16_47_15 : leaf16_47_15.inRoots := high_row leaf16_47_15 high47 47 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_47 : tier16_47.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_47_0,coverleaf16_47_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_47_2,coverleaf16_47_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_47_4,coverleaf16_47_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_47_6,coverleaf16_47_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_47_8,coverleaf16_47_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_47_10,coverleaf16_47_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_47_12,coverleaf16_47_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_47_14,coverleaf16_47_15⟩)⟩)⟩)⟩)
theorem rooted16_47 : tier16_47.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_47_0 rootleaf16_47_1) (Bank.branchRoots rootleaf16_47_2 rootleaf16_47_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_47_4 rootleaf16_47_5) (Bank.branchRoots rootleaf16_47_6 rootleaf16_47_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_47_8 rootleaf16_47_9) (Bank.branchRoots rootleaf16_47_10 rootleaf16_47_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_47_12 rootleaf16_47_13) (Bank.branchRoots rootleaf16_47_14 rootleaf16_47_15))))
end T17.Maps.Layers
