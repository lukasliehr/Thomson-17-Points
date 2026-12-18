import T17.MapSection16_030
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_30_0 : leaf16_30_0.compact = true := by decide +kernel
theorem rootleaf16_30_0 : leaf16_30_0.inRoots := high_row leaf16_30_0 high30 30 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_30_1 : leaf16_30_1.compact = true := by decide +kernel
theorem rootleaf16_30_1 : leaf16_30_1.inRoots := high_row leaf16_30_1 high30 30 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_30_2 : leaf16_30_2.compact = true := by decide +kernel
theorem rootleaf16_30_2 : leaf16_30_2.inRoots := high_row leaf16_30_2 high30 30 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_30_3 : leaf16_30_3.compact = true := by decide +kernel
theorem rootleaf16_30_3 : leaf16_30_3.inRoots := high_row leaf16_30_3 high30 30 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_30_4 : leaf16_30_4.compact = true := by decide +kernel
theorem rootleaf16_30_4 : leaf16_30_4.inRoots := high_row leaf16_30_4 high30 30 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_30_5 : leaf16_30_5.compact = true := by decide +kernel
theorem rootleaf16_30_5 : leaf16_30_5.inRoots := high_row leaf16_30_5 high30 30 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_30_6 : leaf16_30_6.compact = true := by decide +kernel
theorem rootleaf16_30_6 : leaf16_30_6.inRoots := high_row leaf16_30_6 high30 30 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_30_7 : leaf16_30_7.compact = true := by decide +kernel
theorem rootleaf16_30_7 : leaf16_30_7.inRoots := high_row leaf16_30_7 high30 30 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_30_8 : leaf16_30_8.compact = true := by decide +kernel
theorem rootleaf16_30_8 : leaf16_30_8.inRoots := high_row leaf16_30_8 high30 30 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_30_9 : leaf16_30_9.compact = true := by decide +kernel
theorem rootleaf16_30_9 : leaf16_30_9.inRoots := high_row leaf16_30_9 high30 30 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_30_10 : leaf16_30_10.compact = true := by decide +kernel
theorem rootleaf16_30_10 : leaf16_30_10.inRoots := high_row leaf16_30_10 high30 30 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_30_11 : leaf16_30_11.compact = true := by decide +kernel
theorem rootleaf16_30_11 : leaf16_30_11.inRoots := high_row leaf16_30_11 high30 30 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_30_12 : leaf16_30_12.compact = true := by decide +kernel
theorem rootleaf16_30_12 : leaf16_30_12.inRoots := high_row leaf16_30_12 high30 30 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_30_13 : leaf16_30_13.compact = true := by decide +kernel
theorem rootleaf16_30_13 : leaf16_30_13.inRoots := high_row leaf16_30_13 high30 30 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_30_14 : leaf16_30_14.compact = true := by decide +kernel
theorem rootleaf16_30_14 : leaf16_30_14.inRoots := high_row leaf16_30_14 high30 30 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_30_15 : leaf16_30_15.compact = true := by decide +kernel
theorem rootleaf16_30_15 : leaf16_30_15.inRoots := high_row leaf16_30_15 high30 30 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_30 : tier16_30.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_30_0,coverleaf16_30_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_30_2,coverleaf16_30_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_30_4,coverleaf16_30_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_30_6,coverleaf16_30_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_30_8,coverleaf16_30_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_30_10,coverleaf16_30_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_30_12,coverleaf16_30_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_30_14,coverleaf16_30_15⟩)⟩)⟩)⟩)
theorem rooted16_30 : tier16_30.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_30_0 rootleaf16_30_1) (Bank.branchRoots rootleaf16_30_2 rootleaf16_30_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_30_4 rootleaf16_30_5) (Bank.branchRoots rootleaf16_30_6 rootleaf16_30_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_30_8 rootleaf16_30_9) (Bank.branchRoots rootleaf16_30_10 rootleaf16_30_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_30_12 rootleaf16_30_13) (Bank.branchRoots rootleaf16_30_14 rootleaf16_30_15))))
end T17.Maps.Layers
