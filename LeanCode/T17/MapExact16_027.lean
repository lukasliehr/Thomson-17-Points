import T17.MapSection16_027
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_27_0 : leaf16_27_0.compact = true := by decide +kernel
theorem rootleaf16_27_0 : leaf16_27_0.inRoots := high_row leaf16_27_0 high27 27 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_27_1 : leaf16_27_1.compact = true := by decide +kernel
theorem rootleaf16_27_1 : leaf16_27_1.inRoots := high_row leaf16_27_1 high27 27 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_27_2 : leaf16_27_2.compact = true := by decide +kernel
theorem rootleaf16_27_2 : leaf16_27_2.inRoots := high_row leaf16_27_2 high27 27 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_27_3 : leaf16_27_3.compact = true := by decide +kernel
theorem rootleaf16_27_3 : leaf16_27_3.inRoots := high_row leaf16_27_3 high27 27 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_27_4 : leaf16_27_4.compact = true := by decide +kernel
theorem rootleaf16_27_4 : leaf16_27_4.inRoots := high_row leaf16_27_4 high27 27 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_27_5 : leaf16_27_5.compact = true := by decide +kernel
theorem rootleaf16_27_5 : leaf16_27_5.inRoots := high_row leaf16_27_5 high27 27 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_27_6 : leaf16_27_6.compact = true := by decide +kernel
theorem rootleaf16_27_6 : leaf16_27_6.inRoots := high_row leaf16_27_6 high27 27 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_27_7 : leaf16_27_7.compact = true := by decide +kernel
theorem rootleaf16_27_7 : leaf16_27_7.inRoots := high_row leaf16_27_7 high27 27 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_27_8 : leaf16_27_8.compact = true := by decide +kernel
theorem rootleaf16_27_8 : leaf16_27_8.inRoots := high_row leaf16_27_8 high27 27 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_27_9 : leaf16_27_9.compact = true := by decide +kernel
theorem rootleaf16_27_9 : leaf16_27_9.inRoots := high_row leaf16_27_9 high27 27 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_27_10 : leaf16_27_10.compact = true := by decide +kernel
theorem rootleaf16_27_10 : leaf16_27_10.inRoots := high_row leaf16_27_10 high27 27 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_27_11 : leaf16_27_11.compact = true := by decide +kernel
theorem rootleaf16_27_11 : leaf16_27_11.inRoots := high_row leaf16_27_11 high27 27 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_27_12 : leaf16_27_12.compact = true := by decide +kernel
theorem rootleaf16_27_12 : leaf16_27_12.inRoots := high_row leaf16_27_12 high27 27 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_27_13 : leaf16_27_13.compact = true := by decide +kernel
theorem rootleaf16_27_13 : leaf16_27_13.inRoots := high_row leaf16_27_13 high27 27 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_27_14 : leaf16_27_14.compact = true := by decide +kernel
theorem rootleaf16_27_14 : leaf16_27_14.inRoots := high_row leaf16_27_14 high27 27 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_27_15 : leaf16_27_15.compact = true := by decide +kernel
theorem rootleaf16_27_15 : leaf16_27_15.inRoots := high_row leaf16_27_15 high27 27 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_27 : tier16_27.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_27_0,coverleaf16_27_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_27_2,coverleaf16_27_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_27_4,coverleaf16_27_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_27_6,coverleaf16_27_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_27_8,coverleaf16_27_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_27_10,coverleaf16_27_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_27_12,coverleaf16_27_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_27_14,coverleaf16_27_15⟩)⟩)⟩)⟩)
theorem rooted16_27 : tier16_27.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_27_0 rootleaf16_27_1) (Bank.branchRoots rootleaf16_27_2 rootleaf16_27_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_27_4 rootleaf16_27_5) (Bank.branchRoots rootleaf16_27_6 rootleaf16_27_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_27_8 rootleaf16_27_9) (Bank.branchRoots rootleaf16_27_10 rootleaf16_27_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_27_12 rootleaf16_27_13) (Bank.branchRoots rootleaf16_27_14 rootleaf16_27_15))))
end T17.Maps.Layers
