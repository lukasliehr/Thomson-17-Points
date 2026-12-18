import T17.MapSection16_050
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_50_0 : leaf16_50_0.compact = true := by decide +kernel
theorem rootleaf16_50_0 : leaf16_50_0.inRoots := high_row leaf16_50_0 high50 50 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_50_1 : leaf16_50_1.compact = true := by decide +kernel
theorem rootleaf16_50_1 : leaf16_50_1.inRoots := high_row leaf16_50_1 high50 50 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_50_2 : leaf16_50_2.compact = true := by decide +kernel
theorem rootleaf16_50_2 : leaf16_50_2.inRoots := high_row leaf16_50_2 high50 50 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_50_3 : leaf16_50_3.compact = true := by decide +kernel
theorem rootleaf16_50_3 : leaf16_50_3.inRoots := high_row leaf16_50_3 high50 50 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_50_4 : leaf16_50_4.compact = true := by decide +kernel
theorem rootleaf16_50_4 : leaf16_50_4.inRoots := high_row leaf16_50_4 high50 50 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_50_5 : leaf16_50_5.compact = true := by decide +kernel
theorem rootleaf16_50_5 : leaf16_50_5.inRoots := high_row leaf16_50_5 high50 50 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_50_6 : leaf16_50_6.compact = true := by decide +kernel
theorem rootleaf16_50_6 : leaf16_50_6.inRoots := high_row leaf16_50_6 high50 50 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_50_7 : leaf16_50_7.compact = true := by decide +kernel
theorem rootleaf16_50_7 : leaf16_50_7.inRoots := high_row leaf16_50_7 high50 50 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_50_8 : leaf16_50_8.compact = true := by decide +kernel
theorem rootleaf16_50_8 : leaf16_50_8.inRoots := high_row leaf16_50_8 high50 50 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_50_9 : leaf16_50_9.compact = true := by decide +kernel
theorem rootleaf16_50_9 : leaf16_50_9.inRoots := high_row leaf16_50_9 high50 50 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_50_10 : leaf16_50_10.compact = true := by decide +kernel
theorem rootleaf16_50_10 : leaf16_50_10.inRoots := high_row leaf16_50_10 high50 50 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_50_11 : leaf16_50_11.compact = true := by decide +kernel
theorem rootleaf16_50_11 : leaf16_50_11.inRoots := high_row leaf16_50_11 high50 50 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_50_12 : leaf16_50_12.compact = true := by decide +kernel
theorem rootleaf16_50_12 : leaf16_50_12.inRoots := high_row leaf16_50_12 high50 50 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_50_13 : leaf16_50_13.compact = true := by decide +kernel
theorem rootleaf16_50_13 : leaf16_50_13.inRoots := high_row leaf16_50_13 high50 50 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_50_14 : leaf16_50_14.compact = true := by decide +kernel
theorem rootleaf16_50_14 : leaf16_50_14.inRoots := high_row leaf16_50_14 high50 50 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_50_15 : leaf16_50_15.compact = true := by decide +kernel
theorem rootleaf16_50_15 : leaf16_50_15.inRoots := high_row leaf16_50_15 high50 50 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_50 : tier16_50.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_50_0,coverleaf16_50_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_50_2,coverleaf16_50_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_50_4,coverleaf16_50_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_50_6,coverleaf16_50_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_50_8,coverleaf16_50_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_50_10,coverleaf16_50_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_50_12,coverleaf16_50_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_50_14,coverleaf16_50_15⟩)⟩)⟩)⟩)
theorem rooted16_50 : tier16_50.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_50_0 rootleaf16_50_1) (Bank.branchRoots rootleaf16_50_2 rootleaf16_50_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_50_4 rootleaf16_50_5) (Bank.branchRoots rootleaf16_50_6 rootleaf16_50_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_50_8 rootleaf16_50_9) (Bank.branchRoots rootleaf16_50_10 rootleaf16_50_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_50_12 rootleaf16_50_13) (Bank.branchRoots rootleaf16_50_14 rootleaf16_50_15))))
end T17.Maps.Layers
