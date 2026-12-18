import T17.MapSection16_010
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_10_0 : leaf16_10_0.compact = true := by decide +kernel
theorem rootleaf16_10_0 : leaf16_10_0.inRoots := high_row leaf16_10_0 high10 10 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_10_1 : leaf16_10_1.compact = true := by decide +kernel
theorem rootleaf16_10_1 : leaf16_10_1.inRoots := high_row leaf16_10_1 high10 10 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_10_2 : leaf16_10_2.compact = true := by decide +kernel
theorem rootleaf16_10_2 : leaf16_10_2.inRoots := high_row leaf16_10_2 high10 10 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_10_3 : leaf16_10_3.compact = true := by decide +kernel
theorem rootleaf16_10_3 : leaf16_10_3.inRoots := high_row leaf16_10_3 high10 10 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_10_4 : leaf16_10_4.compact = true := by decide +kernel
theorem rootleaf16_10_4 : leaf16_10_4.inRoots := high_row leaf16_10_4 high10 10 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_10_5 : leaf16_10_5.compact = true := by decide +kernel
theorem rootleaf16_10_5 : leaf16_10_5.inRoots := high_row leaf16_10_5 high10 10 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_10_6 : leaf16_10_6.compact = true := by decide +kernel
theorem rootleaf16_10_6 : leaf16_10_6.inRoots := high_row leaf16_10_6 high10 10 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_10_7 : leaf16_10_7.compact = true := by decide +kernel
theorem rootleaf16_10_7 : leaf16_10_7.inRoots := high_row leaf16_10_7 high10 10 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_10_8 : leaf16_10_8.compact = true := by decide +kernel
theorem rootleaf16_10_8 : leaf16_10_8.inRoots := high_row leaf16_10_8 high10 10 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_10_9 : leaf16_10_9.compact = true := by decide +kernel
theorem rootleaf16_10_9 : leaf16_10_9.inRoots := high_row leaf16_10_9 high10 10 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_10_10 : leaf16_10_10.compact = true := by decide +kernel
theorem rootleaf16_10_10 : leaf16_10_10.inRoots := high_row leaf16_10_10 high10 10 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_10_11 : leaf16_10_11.compact = true := by decide +kernel
theorem rootleaf16_10_11 : leaf16_10_11.inRoots := high_row leaf16_10_11 high10 10 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_10_12 : leaf16_10_12.compact = true := by decide +kernel
theorem rootleaf16_10_12 : leaf16_10_12.inRoots := high_row leaf16_10_12 high10 10 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_10_13 : leaf16_10_13.compact = true := by decide +kernel
theorem rootleaf16_10_13 : leaf16_10_13.inRoots := high_row leaf16_10_13 high10 10 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_10_14 : leaf16_10_14.compact = true := by decide +kernel
theorem rootleaf16_10_14 : leaf16_10_14.inRoots := high_row leaf16_10_14 high10 10 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_10_15 : leaf16_10_15.compact = true := by decide +kernel
theorem rootleaf16_10_15 : leaf16_10_15.inRoots := high_row leaf16_10_15 high10 10 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_10 : tier16_10.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_10_0,coverleaf16_10_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_10_2,coverleaf16_10_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_10_4,coverleaf16_10_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_10_6,coverleaf16_10_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_10_8,coverleaf16_10_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_10_10,coverleaf16_10_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_10_12,coverleaf16_10_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_10_14,coverleaf16_10_15⟩)⟩)⟩)⟩)
theorem rooted16_10 : tier16_10.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_10_0 rootleaf16_10_1) (Bank.branchRoots rootleaf16_10_2 rootleaf16_10_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_10_4 rootleaf16_10_5) (Bank.branchRoots rootleaf16_10_6 rootleaf16_10_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_10_8 rootleaf16_10_9) (Bank.branchRoots rootleaf16_10_10 rootleaf16_10_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_10_12 rootleaf16_10_13) (Bank.branchRoots rootleaf16_10_14 rootleaf16_10_15))))
end T17.Maps.Layers
