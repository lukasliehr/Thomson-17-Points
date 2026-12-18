import T17.MapSection16_012
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_12_0 : leaf16_12_0.compact = true := by decide +kernel
theorem rootleaf16_12_0 : leaf16_12_0.inRoots := high_row leaf16_12_0 high12 12 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_12_1 : leaf16_12_1.compact = true := by decide +kernel
theorem rootleaf16_12_1 : leaf16_12_1.inRoots := high_row leaf16_12_1 high12 12 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_12_2 : leaf16_12_2.compact = true := by decide +kernel
theorem rootleaf16_12_2 : leaf16_12_2.inRoots := high_row leaf16_12_2 high12 12 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_12_3 : leaf16_12_3.compact = true := by decide +kernel
theorem rootleaf16_12_3 : leaf16_12_3.inRoots := high_row leaf16_12_3 high12 12 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_12_4 : leaf16_12_4.compact = true := by decide +kernel
theorem rootleaf16_12_4 : leaf16_12_4.inRoots := high_row leaf16_12_4 high12 12 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_12_5 : leaf16_12_5.compact = true := by decide +kernel
theorem rootleaf16_12_5 : leaf16_12_5.inRoots := high_row leaf16_12_5 high12 12 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_12_6 : leaf16_12_6.compact = true := by decide +kernel
theorem rootleaf16_12_6 : leaf16_12_6.inRoots := high_row leaf16_12_6 high12 12 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_12_7 : leaf16_12_7.compact = true := by decide +kernel
theorem rootleaf16_12_7 : leaf16_12_7.inRoots := high_row leaf16_12_7 high12 12 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_12_8 : leaf16_12_8.compact = true := by decide +kernel
theorem rootleaf16_12_8 : leaf16_12_8.inRoots := high_row leaf16_12_8 high12 12 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_12_9 : leaf16_12_9.compact = true := by decide +kernel
theorem rootleaf16_12_9 : leaf16_12_9.inRoots := high_row leaf16_12_9 high12 12 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_12_10 : leaf16_12_10.compact = true := by decide +kernel
theorem rootleaf16_12_10 : leaf16_12_10.inRoots := high_row leaf16_12_10 high12 12 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_12_11 : leaf16_12_11.compact = true := by decide +kernel
theorem rootleaf16_12_11 : leaf16_12_11.inRoots := high_row leaf16_12_11 high12 12 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_12_12 : leaf16_12_12.compact = true := by decide +kernel
theorem rootleaf16_12_12 : leaf16_12_12.inRoots := high_row leaf16_12_12 high12 12 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_12_13 : leaf16_12_13.compact = true := by decide +kernel
theorem rootleaf16_12_13 : leaf16_12_13.inRoots := high_row leaf16_12_13 high12 12 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_12_14 : leaf16_12_14.compact = true := by decide +kernel
theorem rootleaf16_12_14 : leaf16_12_14.inRoots := high_row leaf16_12_14 high12 12 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_12_15 : leaf16_12_15.compact = true := by decide +kernel
theorem rootleaf16_12_15 : leaf16_12_15.inRoots := high_row leaf16_12_15 high12 12 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_12 : tier16_12.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_12_0,coverleaf16_12_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_12_2,coverleaf16_12_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_12_4,coverleaf16_12_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_12_6,coverleaf16_12_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_12_8,coverleaf16_12_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_12_10,coverleaf16_12_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_12_12,coverleaf16_12_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_12_14,coverleaf16_12_15⟩)⟩)⟩)⟩)
theorem rooted16_12 : tier16_12.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_12_0 rootleaf16_12_1) (Bank.branchRoots rootleaf16_12_2 rootleaf16_12_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_12_4 rootleaf16_12_5) (Bank.branchRoots rootleaf16_12_6 rootleaf16_12_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_12_8 rootleaf16_12_9) (Bank.branchRoots rootleaf16_12_10 rootleaf16_12_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_12_12 rootleaf16_12_13) (Bank.branchRoots rootleaf16_12_14 rootleaf16_12_15))))
end T17.Maps.Layers
