import T17.MapSection16_048
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_48_0 : leaf16_48_0.compact = true := by decide +kernel
theorem rootleaf16_48_0 : leaf16_48_0.inRoots := high_row leaf16_48_0 high48 48 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_48_1 : leaf16_48_1.compact = true := by decide +kernel
theorem rootleaf16_48_1 : leaf16_48_1.inRoots := high_row leaf16_48_1 high48 48 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_48_2 : leaf16_48_2.compact = true := by decide +kernel
theorem rootleaf16_48_2 : leaf16_48_2.inRoots := high_row leaf16_48_2 high48 48 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_48_3 : leaf16_48_3.compact = true := by decide +kernel
theorem rootleaf16_48_3 : leaf16_48_3.inRoots := high_row leaf16_48_3 high48 48 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_48_4 : leaf16_48_4.compact = true := by decide +kernel
theorem rootleaf16_48_4 : leaf16_48_4.inRoots := high_row leaf16_48_4 high48 48 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_48_5 : leaf16_48_5.compact = true := by decide +kernel
theorem rootleaf16_48_5 : leaf16_48_5.inRoots := high_row leaf16_48_5 high48 48 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_48_6 : leaf16_48_6.compact = true := by decide +kernel
theorem rootleaf16_48_6 : leaf16_48_6.inRoots := high_row leaf16_48_6 high48 48 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_48_7 : leaf16_48_7.compact = true := by decide +kernel
theorem rootleaf16_48_7 : leaf16_48_7.inRoots := high_row leaf16_48_7 high48 48 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_48_8 : leaf16_48_8.compact = true := by decide +kernel
theorem rootleaf16_48_8 : leaf16_48_8.inRoots := high_row leaf16_48_8 high48 48 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_48_9 : leaf16_48_9.compact = true := by decide +kernel
theorem rootleaf16_48_9 : leaf16_48_9.inRoots := high_row leaf16_48_9 high48 48 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_48_10 : leaf16_48_10.compact = true := by decide +kernel
theorem rootleaf16_48_10 : leaf16_48_10.inRoots := high_row leaf16_48_10 high48 48 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_48_11 : leaf16_48_11.compact = true := by decide +kernel
theorem rootleaf16_48_11 : leaf16_48_11.inRoots := high_row leaf16_48_11 high48 48 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_48_12 : leaf16_48_12.compact = true := by decide +kernel
theorem rootleaf16_48_12 : leaf16_48_12.inRoots := high_row leaf16_48_12 high48 48 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_48_13 : leaf16_48_13.compact = true := by decide +kernel
theorem rootleaf16_48_13 : leaf16_48_13.inRoots := high_row leaf16_48_13 high48 48 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_48_14 : leaf16_48_14.compact = true := by decide +kernel
theorem rootleaf16_48_14 : leaf16_48_14.inRoots := high_row leaf16_48_14 high48 48 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_48_15 : leaf16_48_15.compact = true := by decide +kernel
theorem rootleaf16_48_15 : leaf16_48_15.inRoots := high_row leaf16_48_15 high48 48 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_48 : tier16_48.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_48_0,coverleaf16_48_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_48_2,coverleaf16_48_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_48_4,coverleaf16_48_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_48_6,coverleaf16_48_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_48_8,coverleaf16_48_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_48_10,coverleaf16_48_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_48_12,coverleaf16_48_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_48_14,coverleaf16_48_15⟩)⟩)⟩)⟩)
theorem rooted16_48 : tier16_48.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_48_0 rootleaf16_48_1) (Bank.branchRoots rootleaf16_48_2 rootleaf16_48_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_48_4 rootleaf16_48_5) (Bank.branchRoots rootleaf16_48_6 rootleaf16_48_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_48_8 rootleaf16_48_9) (Bank.branchRoots rootleaf16_48_10 rootleaf16_48_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_48_12 rootleaf16_48_13) (Bank.branchRoots rootleaf16_48_14 rootleaf16_48_15))))
end T17.Maps.Layers
