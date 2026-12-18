import T17.MapSection16_059
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_59_0 : leaf16_59_0.compact = true := by decide +kernel
theorem rootleaf16_59_0 : leaf16_59_0.inRoots := high_row leaf16_59_0 high59 59 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_59_1 : leaf16_59_1.compact = true := by decide +kernel
theorem rootleaf16_59_1 : leaf16_59_1.inRoots := high_row leaf16_59_1 high59 59 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_59_2 : leaf16_59_2.compact = true := by decide +kernel
theorem rootleaf16_59_2 : leaf16_59_2.inRoots := high_row leaf16_59_2 high59 59 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_59_3 : leaf16_59_3.compact = true := by decide +kernel
theorem rootleaf16_59_3 : leaf16_59_3.inRoots := high_row leaf16_59_3 high59 59 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_59_4 : leaf16_59_4.compact = true := by decide +kernel
theorem rootleaf16_59_4 : leaf16_59_4.inRoots := high_row leaf16_59_4 high59 59 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_59_5 : leaf16_59_5.compact = true := by decide +kernel
theorem rootleaf16_59_5 : leaf16_59_5.inRoots := high_row leaf16_59_5 high59 59 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_59_6 : leaf16_59_6.compact = true := by decide +kernel
theorem rootleaf16_59_6 : leaf16_59_6.inRoots := high_row leaf16_59_6 high59 59 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_59_7 : leaf16_59_7.compact = true := by decide +kernel
theorem rootleaf16_59_7 : leaf16_59_7.inRoots := high_row leaf16_59_7 high59 59 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_59_8 : leaf16_59_8.compact = true := by decide +kernel
theorem rootleaf16_59_8 : leaf16_59_8.inRoots := high_row leaf16_59_8 high59 59 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_59_9 : leaf16_59_9.compact = true := by decide +kernel
theorem rootleaf16_59_9 : leaf16_59_9.inRoots := high_row leaf16_59_9 high59 59 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_59_10 : leaf16_59_10.compact = true := by decide +kernel
theorem rootleaf16_59_10 : leaf16_59_10.inRoots := high_row leaf16_59_10 high59 59 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_59_11 : leaf16_59_11.compact = true := by decide +kernel
theorem rootleaf16_59_11 : leaf16_59_11.inRoots := high_row leaf16_59_11 high59 59 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_59_12 : leaf16_59_12.compact = true := by decide +kernel
theorem rootleaf16_59_12 : leaf16_59_12.inRoots := high_row leaf16_59_12 high59 59 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_59_13 : leaf16_59_13.compact = true := by decide +kernel
theorem rootleaf16_59_13 : leaf16_59_13.inRoots := high_row leaf16_59_13 high59 59 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_59_14 : leaf16_59_14.compact = true := by decide +kernel
theorem rootleaf16_59_14 : leaf16_59_14.inRoots := high_row leaf16_59_14 high59 59 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_59_15 : leaf16_59_15.compact = true := by decide +kernel
theorem rootleaf16_59_15 : leaf16_59_15.inRoots := high_row leaf16_59_15 high59 59 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_59 : tier16_59.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_59_0,coverleaf16_59_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_59_2,coverleaf16_59_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_59_4,coverleaf16_59_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_59_6,coverleaf16_59_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_59_8,coverleaf16_59_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_59_10,coverleaf16_59_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_59_12,coverleaf16_59_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_59_14,coverleaf16_59_15⟩)⟩)⟩)⟩)
theorem rooted16_59 : tier16_59.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_59_0 rootleaf16_59_1) (Bank.branchRoots rootleaf16_59_2 rootleaf16_59_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_59_4 rootleaf16_59_5) (Bank.branchRoots rootleaf16_59_6 rootleaf16_59_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_59_8 rootleaf16_59_9) (Bank.branchRoots rootleaf16_59_10 rootleaf16_59_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_59_12 rootleaf16_59_13) (Bank.branchRoots rootleaf16_59_14 rootleaf16_59_15))))
end T17.Maps.Layers
