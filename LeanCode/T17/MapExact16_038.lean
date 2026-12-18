import T17.MapSection16_038
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_38_0 : leaf16_38_0.compact = true := by decide +kernel
theorem rootleaf16_38_0 : leaf16_38_0.inRoots := high_row leaf16_38_0 high38 38 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_38_1 : leaf16_38_1.compact = true := by decide +kernel
theorem rootleaf16_38_1 : leaf16_38_1.inRoots := high_row leaf16_38_1 high38 38 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_38_2 : leaf16_38_2.compact = true := by decide +kernel
theorem rootleaf16_38_2 : leaf16_38_2.inRoots := high_row leaf16_38_2 high38 38 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_38_3 : leaf16_38_3.compact = true := by decide +kernel
theorem rootleaf16_38_3 : leaf16_38_3.inRoots := high_row leaf16_38_3 high38 38 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_38_4 : leaf16_38_4.compact = true := by decide +kernel
theorem rootleaf16_38_4 : leaf16_38_4.inRoots := high_row leaf16_38_4 high38 38 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_38_5 : leaf16_38_5.compact = true := by decide +kernel
theorem rootleaf16_38_5 : leaf16_38_5.inRoots := high_row leaf16_38_5 high38 38 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_38_6 : leaf16_38_6.compact = true := by decide +kernel
theorem rootleaf16_38_6 : leaf16_38_6.inRoots := high_row leaf16_38_6 high38 38 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_38_7 : leaf16_38_7.compact = true := by decide +kernel
theorem rootleaf16_38_7 : leaf16_38_7.inRoots := high_row leaf16_38_7 high38 38 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_38_8 : leaf16_38_8.compact = true := by decide +kernel
theorem rootleaf16_38_8 : leaf16_38_8.inRoots := high_row leaf16_38_8 high38 38 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_38_9 : leaf16_38_9.compact = true := by decide +kernel
theorem rootleaf16_38_9 : leaf16_38_9.inRoots := high_row leaf16_38_9 high38 38 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_38_10 : leaf16_38_10.compact = true := by decide +kernel
theorem rootleaf16_38_10 : leaf16_38_10.inRoots := high_row leaf16_38_10 high38 38 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_38_11 : leaf16_38_11.compact = true := by decide +kernel
theorem rootleaf16_38_11 : leaf16_38_11.inRoots := high_row leaf16_38_11 high38 38 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_38_12 : leaf16_38_12.compact = true := by decide +kernel
theorem rootleaf16_38_12 : leaf16_38_12.inRoots := high_row leaf16_38_12 high38 38 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_38_13 : leaf16_38_13.compact = true := by decide +kernel
theorem rootleaf16_38_13 : leaf16_38_13.inRoots := high_row leaf16_38_13 high38 38 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_38_14 : leaf16_38_14.compact = true := by decide +kernel
theorem rootleaf16_38_14 : leaf16_38_14.inRoots := high_row leaf16_38_14 high38 38 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_38_15 : leaf16_38_15.compact = true := by decide +kernel
theorem rootleaf16_38_15 : leaf16_38_15.inRoots := high_row leaf16_38_15 high38 38 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_38 : tier16_38.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_38_0,coverleaf16_38_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_38_2,coverleaf16_38_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_38_4,coverleaf16_38_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_38_6,coverleaf16_38_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_38_8,coverleaf16_38_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_38_10,coverleaf16_38_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_38_12,coverleaf16_38_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_38_14,coverleaf16_38_15⟩)⟩)⟩)⟩)
theorem rooted16_38 : tier16_38.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_38_0 rootleaf16_38_1) (Bank.branchRoots rootleaf16_38_2 rootleaf16_38_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_38_4 rootleaf16_38_5) (Bank.branchRoots rootleaf16_38_6 rootleaf16_38_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_38_8 rootleaf16_38_9) (Bank.branchRoots rootleaf16_38_10 rootleaf16_38_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_38_12 rootleaf16_38_13) (Bank.branchRoots rootleaf16_38_14 rootleaf16_38_15))))
end T17.Maps.Layers
