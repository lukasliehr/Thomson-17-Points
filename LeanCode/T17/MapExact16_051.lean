import T17.MapSection16_051
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_51_0 : leaf16_51_0.compact = true := by decide +kernel
theorem rootleaf16_51_0 : leaf16_51_0.inRoots := high_row leaf16_51_0 high51 51 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_51_1 : leaf16_51_1.compact = true := by decide +kernel
theorem rootleaf16_51_1 : leaf16_51_1.inRoots := high_row leaf16_51_1 high51 51 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_51_2 : leaf16_51_2.compact = true := by decide +kernel
theorem rootleaf16_51_2 : leaf16_51_2.inRoots := high_row leaf16_51_2 high51 51 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_51_3 : leaf16_51_3.compact = true := by decide +kernel
theorem rootleaf16_51_3 : leaf16_51_3.inRoots := high_row leaf16_51_3 high51 51 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_51_4 : leaf16_51_4.compact = true := by decide +kernel
theorem rootleaf16_51_4 : leaf16_51_4.inRoots := high_row leaf16_51_4 high51 51 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_51_5 : leaf16_51_5.compact = true := by decide +kernel
theorem rootleaf16_51_5 : leaf16_51_5.inRoots := high_row leaf16_51_5 high51 51 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_51_6 : leaf16_51_6.compact = true := by decide +kernel
theorem rootleaf16_51_6 : leaf16_51_6.inRoots := high_row leaf16_51_6 high51 51 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_51_7 : leaf16_51_7.compact = true := by decide +kernel
theorem rootleaf16_51_7 : leaf16_51_7.inRoots := high_row leaf16_51_7 high51 51 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_51_8 : leaf16_51_8.compact = true := by decide +kernel
theorem rootleaf16_51_8 : leaf16_51_8.inRoots := high_row leaf16_51_8 high51 51 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_51_9 : leaf16_51_9.compact = true := by decide +kernel
theorem rootleaf16_51_9 : leaf16_51_9.inRoots := high_row leaf16_51_9 high51 51 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_51_10 : leaf16_51_10.compact = true := by decide +kernel
theorem rootleaf16_51_10 : leaf16_51_10.inRoots := high_row leaf16_51_10 high51 51 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_51_11 : leaf16_51_11.compact = true := by decide +kernel
theorem rootleaf16_51_11 : leaf16_51_11.inRoots := high_row leaf16_51_11 high51 51 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_51_12 : leaf16_51_12.compact = true := by decide +kernel
theorem rootleaf16_51_12 : leaf16_51_12.inRoots := high_row leaf16_51_12 high51 51 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_51_13 : leaf16_51_13.compact = true := by decide +kernel
theorem rootleaf16_51_13 : leaf16_51_13.inRoots := high_row leaf16_51_13 high51 51 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_51_14 : leaf16_51_14.compact = true := by decide +kernel
theorem rootleaf16_51_14 : leaf16_51_14.inRoots := high_row leaf16_51_14 high51 51 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_51_15 : leaf16_51_15.compact = true := by decide +kernel
theorem rootleaf16_51_15 : leaf16_51_15.inRoots := high_row leaf16_51_15 high51 51 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_51 : tier16_51.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_51_0,coverleaf16_51_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_51_2,coverleaf16_51_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_51_4,coverleaf16_51_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_51_6,coverleaf16_51_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_51_8,coverleaf16_51_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_51_10,coverleaf16_51_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_51_12,coverleaf16_51_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_51_14,coverleaf16_51_15⟩)⟩)⟩)⟩)
theorem rooted16_51 : tier16_51.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_51_0 rootleaf16_51_1) (Bank.branchRoots rootleaf16_51_2 rootleaf16_51_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_51_4 rootleaf16_51_5) (Bank.branchRoots rootleaf16_51_6 rootleaf16_51_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_51_8 rootleaf16_51_9) (Bank.branchRoots rootleaf16_51_10 rootleaf16_51_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_51_12 rootleaf16_51_13) (Bank.branchRoots rootleaf16_51_14 rootleaf16_51_15))))
end T17.Maps.Layers
