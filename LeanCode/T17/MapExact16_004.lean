import T17.MapSection16_004
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_4_0 : leaf16_4_0.compact = true := by decide +kernel
theorem rootleaf16_4_0 : leaf16_4_0.inRoots := high_row leaf16_4_0 high4 4 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_4_1 : leaf16_4_1.compact = true := by decide +kernel
theorem rootleaf16_4_1 : leaf16_4_1.inRoots := high_row leaf16_4_1 high4 4 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_4_2 : leaf16_4_2.compact = true := by decide +kernel
theorem rootleaf16_4_2 : leaf16_4_2.inRoots := high_row leaf16_4_2 high4 4 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_4_3 : leaf16_4_3.compact = true := by decide +kernel
theorem rootleaf16_4_3 : leaf16_4_3.inRoots := high_row leaf16_4_3 high4 4 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_4_4 : leaf16_4_4.compact = true := by decide +kernel
theorem rootleaf16_4_4 : leaf16_4_4.inRoots := high_row leaf16_4_4 high4 4 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_4_5 : leaf16_4_5.compact = true := by decide +kernel
theorem rootleaf16_4_5 : leaf16_4_5.inRoots := high_row leaf16_4_5 high4 4 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_4_6 : leaf16_4_6.compact = true := by decide +kernel
theorem rootleaf16_4_6 : leaf16_4_6.inRoots := high_row leaf16_4_6 high4 4 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_4_7 : leaf16_4_7.compact = true := by decide +kernel
theorem rootleaf16_4_7 : leaf16_4_7.inRoots := high_row leaf16_4_7 high4 4 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_4_8 : leaf16_4_8.compact = true := by decide +kernel
theorem rootleaf16_4_8 : leaf16_4_8.inRoots := high_row leaf16_4_8 high4 4 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_4_9 : leaf16_4_9.compact = true := by decide +kernel
theorem rootleaf16_4_9 : leaf16_4_9.inRoots := high_row leaf16_4_9 high4 4 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_4_10 : leaf16_4_10.compact = true := by decide +kernel
theorem rootleaf16_4_10 : leaf16_4_10.inRoots := high_row leaf16_4_10 high4 4 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_4_11 : leaf16_4_11.compact = true := by decide +kernel
theorem rootleaf16_4_11 : leaf16_4_11.inRoots := high_row leaf16_4_11 high4 4 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_4_12 : leaf16_4_12.compact = true := by decide +kernel
theorem rootleaf16_4_12 : leaf16_4_12.inRoots := high_row leaf16_4_12 high4 4 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_4_13 : leaf16_4_13.compact = true := by decide +kernel
theorem rootleaf16_4_13 : leaf16_4_13.inRoots := high_row leaf16_4_13 high4 4 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_4_14 : leaf16_4_14.compact = true := by decide +kernel
theorem rootleaf16_4_14 : leaf16_4_14.inRoots := high_row leaf16_4_14 high4 4 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_4_15 : leaf16_4_15.compact = true := by decide +kernel
theorem rootleaf16_4_15 : leaf16_4_15.inRoots := high_row leaf16_4_15 high4 4 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_4 : tier16_4.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_4_0,coverleaf16_4_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_4_2,coverleaf16_4_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_4_4,coverleaf16_4_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_4_6,coverleaf16_4_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_4_8,coverleaf16_4_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_4_10,coverleaf16_4_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_4_12,coverleaf16_4_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_4_14,coverleaf16_4_15⟩)⟩)⟩)⟩)
theorem rooted16_4 : tier16_4.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_4_0 rootleaf16_4_1) (Bank.branchRoots rootleaf16_4_2 rootleaf16_4_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_4_4 rootleaf16_4_5) (Bank.branchRoots rootleaf16_4_6 rootleaf16_4_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_4_8 rootleaf16_4_9) (Bank.branchRoots rootleaf16_4_10 rootleaf16_4_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_4_12 rootleaf16_4_13) (Bank.branchRoots rootleaf16_4_14 rootleaf16_4_15))))
end T17.Maps.Layers
