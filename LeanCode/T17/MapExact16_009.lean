import T17.MapSection16_009
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_9_0 : leaf16_9_0.compact = true := by decide +kernel
theorem rootleaf16_9_0 : leaf16_9_0.inRoots := high_row leaf16_9_0 high9 9 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_9_1 : leaf16_9_1.compact = true := by decide +kernel
theorem rootleaf16_9_1 : leaf16_9_1.inRoots := high_row leaf16_9_1 high9 9 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_9_2 : leaf16_9_2.compact = true := by decide +kernel
theorem rootleaf16_9_2 : leaf16_9_2.inRoots := high_row leaf16_9_2 high9 9 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_9_3 : leaf16_9_3.compact = true := by decide +kernel
theorem rootleaf16_9_3 : leaf16_9_3.inRoots := high_row leaf16_9_3 high9 9 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_9_4 : leaf16_9_4.compact = true := by decide +kernel
theorem rootleaf16_9_4 : leaf16_9_4.inRoots := high_row leaf16_9_4 high9 9 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_9_5 : leaf16_9_5.compact = true := by decide +kernel
theorem rootleaf16_9_5 : leaf16_9_5.inRoots := high_row leaf16_9_5 high9 9 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_9_6 : leaf16_9_6.compact = true := by decide +kernel
theorem rootleaf16_9_6 : leaf16_9_6.inRoots := high_row leaf16_9_6 high9 9 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_9_7 : leaf16_9_7.compact = true := by decide +kernel
theorem rootleaf16_9_7 : leaf16_9_7.inRoots := high_row leaf16_9_7 high9 9 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_9_8 : leaf16_9_8.compact = true := by decide +kernel
theorem rootleaf16_9_8 : leaf16_9_8.inRoots := high_row leaf16_9_8 high9 9 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_9_9 : leaf16_9_9.compact = true := by decide +kernel
theorem rootleaf16_9_9 : leaf16_9_9.inRoots := high_row leaf16_9_9 high9 9 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_9_10 : leaf16_9_10.compact = true := by decide +kernel
theorem rootleaf16_9_10 : leaf16_9_10.inRoots := high_row leaf16_9_10 high9 9 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_9_11 : leaf16_9_11.compact = true := by decide +kernel
theorem rootleaf16_9_11 : leaf16_9_11.inRoots := high_row leaf16_9_11 high9 9 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_9_12 : leaf16_9_12.compact = true := by decide +kernel
theorem rootleaf16_9_12 : leaf16_9_12.inRoots := high_row leaf16_9_12 high9 9 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_9_13 : leaf16_9_13.compact = true := by decide +kernel
theorem rootleaf16_9_13 : leaf16_9_13.inRoots := high_row leaf16_9_13 high9 9 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_9_14 : leaf16_9_14.compact = true := by decide +kernel
theorem rootleaf16_9_14 : leaf16_9_14.inRoots := high_row leaf16_9_14 high9 9 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_9_15 : leaf16_9_15.compact = true := by decide +kernel
theorem rootleaf16_9_15 : leaf16_9_15.inRoots := high_row leaf16_9_15 high9 9 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_9 : tier16_9.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_9_0,coverleaf16_9_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_9_2,coverleaf16_9_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_9_4,coverleaf16_9_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_9_6,coverleaf16_9_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_9_8,coverleaf16_9_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_9_10,coverleaf16_9_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_9_12,coverleaf16_9_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_9_14,coverleaf16_9_15⟩)⟩)⟩)⟩)
theorem rooted16_9 : tier16_9.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_9_0 rootleaf16_9_1) (Bank.branchRoots rootleaf16_9_2 rootleaf16_9_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_9_4 rootleaf16_9_5) (Bank.branchRoots rootleaf16_9_6 rootleaf16_9_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_9_8 rootleaf16_9_9) (Bank.branchRoots rootleaf16_9_10 rootleaf16_9_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_9_12 rootleaf16_9_13) (Bank.branchRoots rootleaf16_9_14 rootleaf16_9_15))))
end T17.Maps.Layers
