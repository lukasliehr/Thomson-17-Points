import T17.MapSection16_045
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_45_0 : leaf16_45_0.compact = true := by decide +kernel
theorem rootleaf16_45_0 : leaf16_45_0.inRoots := high_row leaf16_45_0 high45 45 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_45_1 : leaf16_45_1.compact = true := by decide +kernel
theorem rootleaf16_45_1 : leaf16_45_1.inRoots := high_row leaf16_45_1 high45 45 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_45_2 : leaf16_45_2.compact = true := by decide +kernel
theorem rootleaf16_45_2 : leaf16_45_2.inRoots := high_row leaf16_45_2 high45 45 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_45_3 : leaf16_45_3.compact = true := by decide +kernel
theorem rootleaf16_45_3 : leaf16_45_3.inRoots := high_row leaf16_45_3 high45 45 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_45_4 : leaf16_45_4.compact = true := by decide +kernel
theorem rootleaf16_45_4 : leaf16_45_4.inRoots := high_row leaf16_45_4 high45 45 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_45_5 : leaf16_45_5.compact = true := by decide +kernel
theorem rootleaf16_45_5 : leaf16_45_5.inRoots := high_row leaf16_45_5 high45 45 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_45_6 : leaf16_45_6.compact = true := by decide +kernel
theorem rootleaf16_45_6 : leaf16_45_6.inRoots := high_row leaf16_45_6 high45 45 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_45_7 : leaf16_45_7.compact = true := by decide +kernel
theorem rootleaf16_45_7 : leaf16_45_7.inRoots := high_row leaf16_45_7 high45 45 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_45_8 : leaf16_45_8.compact = true := by decide +kernel
theorem rootleaf16_45_8 : leaf16_45_8.inRoots := high_row leaf16_45_8 high45 45 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_45_9 : leaf16_45_9.compact = true := by decide +kernel
theorem rootleaf16_45_9 : leaf16_45_9.inRoots := high_row leaf16_45_9 high45 45 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_45_10 : leaf16_45_10.compact = true := by decide +kernel
theorem rootleaf16_45_10 : leaf16_45_10.inRoots := high_row leaf16_45_10 high45 45 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_45_11 : leaf16_45_11.compact = true := by decide +kernel
theorem rootleaf16_45_11 : leaf16_45_11.inRoots := high_row leaf16_45_11 high45 45 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_45_12 : leaf16_45_12.compact = true := by decide +kernel
theorem rootleaf16_45_12 : leaf16_45_12.inRoots := high_row leaf16_45_12 high45 45 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_45_13 : leaf16_45_13.compact = true := by decide +kernel
theorem rootleaf16_45_13 : leaf16_45_13.inRoots := high_row leaf16_45_13 high45 45 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_45_14 : leaf16_45_14.compact = true := by decide +kernel
theorem rootleaf16_45_14 : leaf16_45_14.inRoots := high_row leaf16_45_14 high45 45 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_45_15 : leaf16_45_15.compact = true := by decide +kernel
theorem rootleaf16_45_15 : leaf16_45_15.inRoots := high_row leaf16_45_15 high45 45 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_45 : tier16_45.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_45_0,coverleaf16_45_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_45_2,coverleaf16_45_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_45_4,coverleaf16_45_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_45_6,coverleaf16_45_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_45_8,coverleaf16_45_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_45_10,coverleaf16_45_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_45_12,coverleaf16_45_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_45_14,coverleaf16_45_15⟩)⟩)⟩)⟩)
theorem rooted16_45 : tier16_45.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_45_0 rootleaf16_45_1) (Bank.branchRoots rootleaf16_45_2 rootleaf16_45_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_45_4 rootleaf16_45_5) (Bank.branchRoots rootleaf16_45_6 rootleaf16_45_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_45_8 rootleaf16_45_9) (Bank.branchRoots rootleaf16_45_10 rootleaf16_45_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_45_12 rootleaf16_45_13) (Bank.branchRoots rootleaf16_45_14 rootleaf16_45_15))))
end T17.Maps.Layers
