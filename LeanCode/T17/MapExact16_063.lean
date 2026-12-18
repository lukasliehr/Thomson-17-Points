import T17.MapSection16_063
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_63_0 : leaf16_63_0.compact = true := by decide +kernel
theorem rootleaf16_63_0 : leaf16_63_0.inRoots := high_row leaf16_63_0 high63 63 0 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_63_1 : leaf16_63_1.compact = true := by decide +kernel
theorem rootleaf16_63_1 : leaf16_63_1.inRoots := high_row leaf16_63_1 high63 63 1 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_63_2 : leaf16_63_2.compact = true := by decide +kernel
theorem rootleaf16_63_2 : leaf16_63_2.inRoots := high_row leaf16_63_2 high63 63 2 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_63_3 : leaf16_63_3.compact = true := by decide +kernel
theorem rootleaf16_63_3 : leaf16_63_3.inRoots := high_row leaf16_63_3 high63 63 3 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_63_4 : leaf16_63_4.compact = true := by decide +kernel
theorem rootleaf16_63_4 : leaf16_63_4.inRoots := high_row leaf16_63_4 high63 63 4 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_63_5 : leaf16_63_5.compact = true := by decide +kernel
theorem rootleaf16_63_5 : leaf16_63_5.inRoots := high_row leaf16_63_5 high63 63 5 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_63_6 : leaf16_63_6.compact = true := by decide +kernel
theorem rootleaf16_63_6 : leaf16_63_6.inRoots := high_row leaf16_63_6 high63 63 6 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_63_7 : leaf16_63_7.compact = true := by decide +kernel
theorem rootleaf16_63_7 : leaf16_63_7.inRoots := high_row leaf16_63_7 high63 63 7 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_63_8 : leaf16_63_8.compact = true := by decide +kernel
theorem rootleaf16_63_8 : leaf16_63_8.inRoots := high_row leaf16_63_8 high63 63 8 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_63_9 : leaf16_63_9.compact = true := by decide +kernel
theorem rootleaf16_63_9 : leaf16_63_9.inRoots := high_row leaf16_63_9 high63 63 9 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_63_10 : leaf16_63_10.compact = true := by decide +kernel
theorem rootleaf16_63_10 : leaf16_63_10.inRoots := high_row leaf16_63_10 high63 63 10 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_63_11 : leaf16_63_11.compact = true := by decide +kernel
theorem rootleaf16_63_11 : leaf16_63_11.inRoots := high_row leaf16_63_11 high63 63 11 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_63_12 : leaf16_63_12.compact = true := by decide +kernel
theorem rootleaf16_63_12 : leaf16_63_12.inRoots := high_row leaf16_63_12 high63 63 12 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_63_13 : leaf16_63_13.compact = true := by decide +kernel
theorem rootleaf16_63_13 : leaf16_63_13.inRoots := high_row leaf16_63_13 high63 63 13 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_63_14 : leaf16_63_14.compact = true := by decide +kernel
theorem rootleaf16_63_14 : leaf16_63_14.inRoots := high_row leaf16_63_14 high63 63 14 rfl (by decide +kernel) (by decide +kernel)
theorem coverleaf16_63_15 : leaf16_63_15.compact = true := by decide +kernel
theorem rootleaf16_63_15 : leaf16_63_15.inRoots := high_row leaf16_63_15 high63 63 15 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_63 : tier16_63.compact = true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_63_0,coverleaf16_63_1⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_63_2,coverleaf16_63_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_63_4,coverleaf16_63_5⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_63_6,coverleaf16_63_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_63_8,coverleaf16_63_9⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_63_10,coverleaf16_63_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨coverleaf16_63_12,coverleaf16_63_13⟩),(Bool.and_eq_true_iff.mpr ⟨coverleaf16_63_14,coverleaf16_63_15⟩)⟩)⟩)⟩)
theorem rooted16_63 : tier16_63.inRoots := (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_63_0 rootleaf16_63_1) (Bank.branchRoots rootleaf16_63_2 rootleaf16_63_3)) (Bank.branchRoots (Bank.branchRoots rootleaf16_63_4 rootleaf16_63_5) (Bank.branchRoots rootleaf16_63_6 rootleaf16_63_7))) (Bank.branchRoots (Bank.branchRoots (Bank.branchRoots rootleaf16_63_8 rootleaf16_63_9) (Bank.branchRoots rootleaf16_63_10 rootleaf16_63_11)) (Bank.branchRoots (Bank.branchRoots rootleaf16_63_12 rootleaf16_63_13) (Bank.branchRoots rootleaf16_63_14 rootleaf16_63_15))))
end T17.Maps.Layers
