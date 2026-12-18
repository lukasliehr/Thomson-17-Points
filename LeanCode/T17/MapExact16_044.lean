import T17.MapSection16_044
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_44_0 : leaf16_44_0.compact = true := by decide +kernel
theorem rootleaf16_44_0 : leaf16_44_0.inRoots := high_row leaf16_44_0 high44 44 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_44_1 : leaf16_44_1.compact = true := by decide +kernel
theorem rootleaf16_44_1 : leaf16_44_1.inRoots := high_row leaf16_44_1 high44 44 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_44_2 : leaf16_44_2.compact = true := by decide +kernel
theorem rootleaf16_44_2 : leaf16_44_2.inRoots := high_row leaf16_44_2 high44 44 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_44_3 : leaf16_44_3.compact = true := by decide +kernel
theorem rootleaf16_44_3 : leaf16_44_3.inRoots := high_row leaf16_44_3 high44 44 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_44_4 : leaf16_44_4.compact = true := by decide +kernel
theorem rootleaf16_44_4 : leaf16_44_4.inRoots := high_row leaf16_44_4 high44 44 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_44_5 : leaf16_44_5.compact = true := by decide +kernel
theorem rootleaf16_44_5 : leaf16_44_5.inRoots := high_row leaf16_44_5 high44 44 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_44_6 : leaf16_44_6.compact = true := by decide +kernel
theorem rootleaf16_44_6 : leaf16_44_6.inRoots := high_row leaf16_44_6 high44 44 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_44_7 : leaf16_44_7.compact = true := by decide +kernel
theorem rootleaf16_44_7 : leaf16_44_7.inRoots := high_row leaf16_44_7 high44 44 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_44_8 : leaf16_44_8.compact = true := by decide +kernel
theorem rootleaf16_44_8 : leaf16_44_8.inRoots := high_row leaf16_44_8 high44 44 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_44_9 : leaf16_44_9.compact = true := by decide +kernel
theorem rootleaf16_44_9 : leaf16_44_9.inRoots := high_row leaf16_44_9 high44 44 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_44_10 : leaf16_44_10.compact = true := by decide +kernel
theorem rootleaf16_44_10 : leaf16_44_10.inRoots := high_row leaf16_44_10 high44 44 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_44_11 : leaf16_44_11.compact = true := by decide +kernel
theorem rootleaf16_44_11 : leaf16_44_11.inRoots := high_row leaf16_44_11 high44 44 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_44_12 : leaf16_44_12.compact = true := by decide +kernel
theorem rootleaf16_44_12 : leaf16_44_12.inRoots := high_row leaf16_44_12 high44 44 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_44_13 : leaf16_44_13.compact = true := by decide +kernel
theorem rootleaf16_44_13 : leaf16_44_13.inRoots := high_row leaf16_44_13 high44 44 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_44_14 : leaf16_44_14.compact = true := by decide +kernel
theorem rootleaf16_44_14 : leaf16_44_14.inRoots := high_row leaf16_44_14 high44 44 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_44_15 : leaf16_44_15.compact = true := by decide +kernel
theorem rootleaf16_44_15 : leaf16_44_15.inRoots := high_row leaf16_44_15 high44 44 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_44 : tier16_44.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_44_0,coverleaf16_44_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_44_2,coverleaf16_44_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_44_4,coverleaf16_44_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_44_6,coverleaf16_44_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_44_8,coverleaf16_44_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_44_10,coverleaf16_44_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_44_12,coverleaf16_44_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_44_14,coverleaf16_44_15⟩)⟩)⟩)⟩)
theorem rooted16_44 : tier16_44.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_44_0 rootleaf16_44_1) (Bank.branchRoots rootleaf16_44_2 rootleaf16_44_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_44_4 rootleaf16_44_5) (Bank.branchRoots rootleaf16_44_6 rootleaf16_44_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_44_8 rootleaf16_44_9) (Bank.branchRoots rootleaf16_44_10 rootleaf16_44_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_44_12 rootleaf16_44_13) (Bank.branchRoots rootleaf16_44_14 rootleaf16_44_15))))
end T17.Maps.Layers
