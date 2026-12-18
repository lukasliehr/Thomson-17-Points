import T17.MapSection16_060
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_60_0 : leaf16_60_0.compact = true := by decide +kernel
theorem rootleaf16_60_0 : leaf16_60_0.inRoots := high_row leaf16_60_0 high60 60 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_60_1 : leaf16_60_1.compact = true := by decide +kernel
theorem rootleaf16_60_1 : leaf16_60_1.inRoots := high_row leaf16_60_1 high60 60 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_60_2 : leaf16_60_2.compact = true := by decide +kernel
theorem rootleaf16_60_2 : leaf16_60_2.inRoots := high_row leaf16_60_2 high60 60 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_60_3 : leaf16_60_3.compact = true := by decide +kernel
theorem rootleaf16_60_3 : leaf16_60_3.inRoots := high_row leaf16_60_3 high60 60 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_60_4 : leaf16_60_4.compact = true := by decide +kernel
theorem rootleaf16_60_4 : leaf16_60_4.inRoots := high_row leaf16_60_4 high60 60 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_60_5 : leaf16_60_5.compact = true := by decide +kernel
theorem rootleaf16_60_5 : leaf16_60_5.inRoots := high_row leaf16_60_5 high60 60 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_60_6 : leaf16_60_6.compact = true := by decide +kernel
theorem rootleaf16_60_6 : leaf16_60_6.inRoots := high_row leaf16_60_6 high60 60 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_60_7 : leaf16_60_7.compact = true := by decide +kernel
theorem rootleaf16_60_7 : leaf16_60_7.inRoots := high_row leaf16_60_7 high60 60 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_60_8 : leaf16_60_8.compact = true := by decide +kernel
theorem rootleaf16_60_8 : leaf16_60_8.inRoots := high_row leaf16_60_8 high60 60 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_60_9 : leaf16_60_9.compact = true := by decide +kernel
theorem rootleaf16_60_9 : leaf16_60_9.inRoots := high_row leaf16_60_9 high60 60 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_60_10 : leaf16_60_10.compact = true := by decide +kernel
theorem rootleaf16_60_10 : leaf16_60_10.inRoots := high_row leaf16_60_10 high60 60 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_60_11 : leaf16_60_11.compact = true := by decide +kernel
theorem rootleaf16_60_11 : leaf16_60_11.inRoots := high_row leaf16_60_11 high60 60 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_60_12 : leaf16_60_12.compact = true := by decide +kernel
theorem rootleaf16_60_12 : leaf16_60_12.inRoots := high_row leaf16_60_12 high60 60 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_60_13 : leaf16_60_13.compact = true := by decide +kernel
theorem rootleaf16_60_13 : leaf16_60_13.inRoots := high_row leaf16_60_13 high60 60 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_60_14 : leaf16_60_14.compact = true := by decide +kernel
theorem rootleaf16_60_14 : leaf16_60_14.inRoots := high_row leaf16_60_14 high60 60 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_60_15 : leaf16_60_15.compact = true := by decide +kernel
theorem rootleaf16_60_15 : leaf16_60_15.inRoots := high_row leaf16_60_15 high60 60 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_60 : tier16_60.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_60_0,coverleaf16_60_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_60_2,coverleaf16_60_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_60_4,coverleaf16_60_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_60_6,coverleaf16_60_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_60_8,coverleaf16_60_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_60_10,coverleaf16_60_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_60_12,coverleaf16_60_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_60_14,coverleaf16_60_15⟩)⟩)⟩)⟩)
theorem rooted16_60 : tier16_60.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_60_0 rootleaf16_60_1) (Bank.branchRoots rootleaf16_60_2 rootleaf16_60_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_60_4 rootleaf16_60_5) (Bank.branchRoots rootleaf16_60_6 rootleaf16_60_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_60_8 rootleaf16_60_9) (Bank.branchRoots rootleaf16_60_10 rootleaf16_60_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_60_12 rootleaf16_60_13) (Bank.branchRoots rootleaf16_60_14 rootleaf16_60_15))))
end T17.Maps.Layers
