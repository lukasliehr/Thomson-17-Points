import T17.MapSection16_046
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_46_0 : leaf16_46_0.compact = true := by decide +kernel
theorem rootleaf16_46_0 : leaf16_46_0.inRoots := high_row leaf16_46_0 high46 46 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_46_1 : leaf16_46_1.compact = true := by decide +kernel
theorem rootleaf16_46_1 : leaf16_46_1.inRoots := high_row leaf16_46_1 high46 46 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_46_2 : leaf16_46_2.compact = true := by decide +kernel
theorem rootleaf16_46_2 : leaf16_46_2.inRoots := high_row leaf16_46_2 high46 46 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_46_3 : leaf16_46_3.compact = true := by decide +kernel
theorem rootleaf16_46_3 : leaf16_46_3.inRoots := high_row leaf16_46_3 high46 46 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_46_4 : leaf16_46_4.compact = true := by decide +kernel
theorem rootleaf16_46_4 : leaf16_46_4.inRoots := high_row leaf16_46_4 high46 46 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_46_5 : leaf16_46_5.compact = true := by decide +kernel
theorem rootleaf16_46_5 : leaf16_46_5.inRoots := high_row leaf16_46_5 high46 46 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_46_6 : leaf16_46_6.compact = true := by decide +kernel
theorem rootleaf16_46_6 : leaf16_46_6.inRoots := high_row leaf16_46_6 high46 46 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_46_7 : leaf16_46_7.compact = true := by decide +kernel
theorem rootleaf16_46_7 : leaf16_46_7.inRoots := high_row leaf16_46_7 high46 46 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_46_8 : leaf16_46_8.compact = true := by decide +kernel
theorem rootleaf16_46_8 : leaf16_46_8.inRoots := high_row leaf16_46_8 high46 46 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_46_9 : leaf16_46_9.compact = true := by decide +kernel
theorem rootleaf16_46_9 : leaf16_46_9.inRoots := high_row leaf16_46_9 high46 46 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_46_10 : leaf16_46_10.compact = true := by decide +kernel
theorem rootleaf16_46_10 : leaf16_46_10.inRoots := high_row leaf16_46_10 high46 46 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_46_11 : leaf16_46_11.compact = true := by decide +kernel
theorem rootleaf16_46_11 : leaf16_46_11.inRoots := high_row leaf16_46_11 high46 46 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_46_12 : leaf16_46_12.compact = true := by decide +kernel
theorem rootleaf16_46_12 : leaf16_46_12.inRoots := high_row leaf16_46_12 high46 46 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_46_13 : leaf16_46_13.compact = true := by decide +kernel
theorem rootleaf16_46_13 : leaf16_46_13.inRoots := high_row leaf16_46_13 high46 46 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_46_14 : leaf16_46_14.compact = true := by decide +kernel
theorem rootleaf16_46_14 : leaf16_46_14.inRoots := high_row leaf16_46_14 high46 46 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_46_15 : leaf16_46_15.compact = true := by decide +kernel
theorem rootleaf16_46_15 : leaf16_46_15.inRoots := high_row leaf16_46_15 high46 46 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_46 : tier16_46.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_46_0,coverleaf16_46_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_46_2,coverleaf16_46_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_46_4,coverleaf16_46_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_46_6,coverleaf16_46_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_46_8,coverleaf16_46_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_46_10,coverleaf16_46_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_46_12,coverleaf16_46_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_46_14,coverleaf16_46_15⟩)⟩)⟩)⟩)
theorem rooted16_46 : tier16_46.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_46_0 rootleaf16_46_1) (Bank.branchRoots rootleaf16_46_2 rootleaf16_46_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_46_4 rootleaf16_46_5) (Bank.branchRoots rootleaf16_46_6 rootleaf16_46_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_46_8 rootleaf16_46_9) (Bank.branchRoots rootleaf16_46_10 rootleaf16_46_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_46_12 rootleaf16_46_13) (Bank.branchRoots rootleaf16_46_14 rootleaf16_46_15))))
end T17.Maps.Layers
