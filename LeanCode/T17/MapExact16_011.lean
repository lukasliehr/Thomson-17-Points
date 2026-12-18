import T17.MapSection16_011
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_11_0 : leaf16_11_0.compact = true := by decide +kernel
theorem rootleaf16_11_0 : leaf16_11_0.inRoots := high_row leaf16_11_0 high11 11 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_11_1 : leaf16_11_1.compact = true := by decide +kernel
theorem rootleaf16_11_1 : leaf16_11_1.inRoots := high_row leaf16_11_1 high11 11 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_11_2 : leaf16_11_2.compact = true := by decide +kernel
theorem rootleaf16_11_2 : leaf16_11_2.inRoots := high_row leaf16_11_2 high11 11 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_11_3 : leaf16_11_3.compact = true := by decide +kernel
theorem rootleaf16_11_3 : leaf16_11_3.inRoots := high_row leaf16_11_3 high11 11 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_11_4 : leaf16_11_4.compact = true := by decide +kernel
theorem rootleaf16_11_4 : leaf16_11_4.inRoots := high_row leaf16_11_4 high11 11 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_11_5 : leaf16_11_5.compact = true := by decide +kernel
theorem rootleaf16_11_5 : leaf16_11_5.inRoots := high_row leaf16_11_5 high11 11 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_11_6 : leaf16_11_6.compact = true := by decide +kernel
theorem rootleaf16_11_6 : leaf16_11_6.inRoots := high_row leaf16_11_6 high11 11 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_11_7 : leaf16_11_7.compact = true := by decide +kernel
theorem rootleaf16_11_7 : leaf16_11_7.inRoots := high_row leaf16_11_7 high11 11 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_11_8 : leaf16_11_8.compact = true := by decide +kernel
theorem rootleaf16_11_8 : leaf16_11_8.inRoots := high_row leaf16_11_8 high11 11 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_11_9 : leaf16_11_9.compact = true := by decide +kernel
theorem rootleaf16_11_9 : leaf16_11_9.inRoots := high_row leaf16_11_9 high11 11 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_11_10 : leaf16_11_10.compact = true := by decide +kernel
theorem rootleaf16_11_10 : leaf16_11_10.inRoots := high_row leaf16_11_10 high11 11 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_11_11 : leaf16_11_11.compact = true := by decide +kernel
theorem rootleaf16_11_11 : leaf16_11_11.inRoots := high_row leaf16_11_11 high11 11 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_11_12 : leaf16_11_12.compact = true := by decide +kernel
theorem rootleaf16_11_12 : leaf16_11_12.inRoots := high_row leaf16_11_12 high11 11 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_11_13 : leaf16_11_13.compact = true := by decide +kernel
theorem rootleaf16_11_13 : leaf16_11_13.inRoots := high_row leaf16_11_13 high11 11 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_11_14 : leaf16_11_14.compact = true := by decide +kernel
theorem rootleaf16_11_14 : leaf16_11_14.inRoots := high_row leaf16_11_14 high11 11 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_11_15 : leaf16_11_15.compact = true := by decide +kernel
theorem rootleaf16_11_15 : leaf16_11_15.inRoots := high_row leaf16_11_15 high11 11 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_11 : tier16_11.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_11_0,coverleaf16_11_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_11_2,coverleaf16_11_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_11_4,coverleaf16_11_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_11_6,coverleaf16_11_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_11_8,coverleaf16_11_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_11_10,coverleaf16_11_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_11_12,coverleaf16_11_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_11_14,coverleaf16_11_15⟩)⟩)⟩)⟩)
theorem rooted16_11 : tier16_11.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_11_0 rootleaf16_11_1) (Bank.branchRoots rootleaf16_11_2 rootleaf16_11_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_11_4 rootleaf16_11_5) (Bank.branchRoots rootleaf16_11_6 rootleaf16_11_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_11_8 rootleaf16_11_9) (Bank.branchRoots rootleaf16_11_10 rootleaf16_11_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_11_12 rootleaf16_11_13) (Bank.branchRoots rootleaf16_11_14 rootleaf16_11_15))))
end T17.Maps.Layers
