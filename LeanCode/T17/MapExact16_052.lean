import T17.MapSection16_052
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_52_0 : leaf16_52_0.compact = true := by decide +kernel
theorem rootleaf16_52_0 : leaf16_52_0.inRoots := high_row leaf16_52_0 high52 52 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_52_1 : leaf16_52_1.compact = true := by decide +kernel
theorem rootleaf16_52_1 : leaf16_52_1.inRoots := high_row leaf16_52_1 high52 52 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_52_2 : leaf16_52_2.compact = true := by decide +kernel
theorem rootleaf16_52_2 : leaf16_52_2.inRoots := high_row leaf16_52_2 high52 52 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_52_3 : leaf16_52_3.compact = true := by decide +kernel
theorem rootleaf16_52_3 : leaf16_52_3.inRoots := high_row leaf16_52_3 high52 52 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_52_4 : leaf16_52_4.compact = true := by decide +kernel
theorem rootleaf16_52_4 : leaf16_52_4.inRoots := high_row leaf16_52_4 high52 52 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_52_5 : leaf16_52_5.compact = true := by decide +kernel
theorem rootleaf16_52_5 : leaf16_52_5.inRoots := high_row leaf16_52_5 high52 52 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_52_6 : leaf16_52_6.compact = true := by decide +kernel
theorem rootleaf16_52_6 : leaf16_52_6.inRoots := high_row leaf16_52_6 high52 52 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_52_7 : leaf16_52_7.compact = true := by decide +kernel
theorem rootleaf16_52_7 : leaf16_52_7.inRoots := high_row leaf16_52_7 high52 52 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_52_8 : leaf16_52_8.compact = true := by decide +kernel
theorem rootleaf16_52_8 : leaf16_52_8.inRoots := high_row leaf16_52_8 high52 52 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_52_9 : leaf16_52_9.compact = true := by decide +kernel
theorem rootleaf16_52_9 : leaf16_52_9.inRoots := high_row leaf16_52_9 high52 52 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_52_10 : leaf16_52_10.compact = true := by decide +kernel
theorem rootleaf16_52_10 : leaf16_52_10.inRoots := high_row leaf16_52_10 high52 52 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_52_11 : leaf16_52_11.compact = true := by decide +kernel
theorem rootleaf16_52_11 : leaf16_52_11.inRoots := high_row leaf16_52_11 high52 52 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_52_12 : leaf16_52_12.compact = true := by decide +kernel
theorem rootleaf16_52_12 : leaf16_52_12.inRoots := high_row leaf16_52_12 high52 52 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_52_13 : leaf16_52_13.compact = true := by decide +kernel
theorem rootleaf16_52_13 : leaf16_52_13.inRoots := high_row leaf16_52_13 high52 52 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_52_14 : leaf16_52_14.compact = true := by decide +kernel
theorem rootleaf16_52_14 : leaf16_52_14.inRoots := high_row leaf16_52_14 high52 52 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_52_15 : leaf16_52_15.compact = true := by decide +kernel
theorem rootleaf16_52_15 : leaf16_52_15.inRoots := high_row leaf16_52_15 high52 52 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_52 : tier16_52.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_52_0,coverleaf16_52_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_52_2,coverleaf16_52_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_52_4,coverleaf16_52_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_52_6,coverleaf16_52_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_52_8,coverleaf16_52_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_52_10,coverleaf16_52_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_52_12,coverleaf16_52_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_52_14,coverleaf16_52_15⟩)⟩)⟩)⟩)
theorem rooted16_52 : tier16_52.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_52_0 rootleaf16_52_1) (Bank.branchRoots rootleaf16_52_2 rootleaf16_52_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_52_4 rootleaf16_52_5) (Bank.branchRoots rootleaf16_52_6 rootleaf16_52_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_52_8 rootleaf16_52_9) (Bank.branchRoots rootleaf16_52_10 rootleaf16_52_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_52_12 rootleaf16_52_13) (Bank.branchRoots rootleaf16_52_14 rootleaf16_52_15))))
end T17.Maps.Layers
