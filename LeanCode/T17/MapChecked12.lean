import T17.MapChecks12_00
import T17.MapChecks12_01
import T17.MapChecks12_02
import T17.MapChecks12_03
import T17.MapChecks12_04
import T17.MapChecks12_05
import T17.MapChecks12_06
import T17.MapChecks12_07
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

private theorem onCons {x : Row} {l : List Row}
    (a : fastRow output12 12 x = true) (b : allList (fastRow output12 12) l = true) :
    allList (fastRow output12 12) (x::l) = true := Bool.and_eq_true_iff.mpr ⟨a,b⟩

theorem layout12 : allList layout output12 = true := by decide +kernel

theorem accepted12 : allList (fastRow output12 12) input12 = true :=
  onCons row12_0 (
  onCons row12_1 (
  onCons row12_2 (
  onCons row12_3 (
  onCons row12_4 (
  onCons row12_5 (
  onCons row12_6 (
  onCons row12_7 (
  onCons row12_8 (
  onCons row12_9 (
  onCons row12_10 (
  onCons row12_11 (
  onCons row12_12 (
  onCons row12_13 (
  onCons row12_14 (
  onCons row12_15 (
  onCons row12_16 (
  onCons row12_17 (
  onCons row12_18 (
  onCons row12_19 (
  onCons row12_20 (
  onCons row12_21 (
  onCons row12_22 (
  onCons row12_23 (
  onCons row12_24 (
  onCons row12_25 (
  onCons row12_26 (
  onCons row12_27 (
  onCons row12_28 (
  onCons row12_29 (
  onCons row12_30 (
  onCons row12_31 (
  onCons row12_32 (
  onCons row12_33 (
  onCons row12_34 (
  onCons row12_35 (
  onCons row12_36 (
  onCons row12_37 (
  onCons row12_38 (
  onCons row12_39 (
  onCons row12_40 (
  onCons row12_41 (
  onCons row12_42 (
  onCons row12_43 (
  onCons row12_44 (
  onCons row12_45 (
  onCons row12_46 (
  onCons row12_47 (
  onCons row12_48 (
  onCons row12_49 (
  onCons row12_50 (
  onCons row12_51 (
  onCons row12_52 (
  onCons row12_53 (
  onCons row12_54 (
  onCons row12_55 (
  onCons row12_56 (
  onCons row12_57 (
  onCons row12_58 (
  onCons row12_59 (
  onCons row12_60 (
  onCons row12_61 (
  onCons row12_62 (
  onCons row12_63 (
  onCons row12_64 (
  onCons row12_65 (
  onCons row12_66 (
  onCons row12_67 (
  onCons row12_68 (
  onCons row12_69 (
  onCons row12_70 (
  onCons row12_71 (
  onCons row12_72 (
  onCons row12_73 (
  onCons row12_74 (
  onCons row12_75 (
  onCons row12_76 (
  onCons row12_77 (
  onCons row12_78 (
  onCons row12_79 (
  onCons row12_80 (
  onCons row12_81 (
  onCons row12_82 (
  onCons row12_83 (
  onCons row12_84 (
  onCons row12_85 (
  onCons row12_86 ((rfl : allList (fastRow output12 12) [] = true))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem checked12 : level 12 input12 output12 = true :=
  fast_sound (Bool.and_eq_true_iff.mpr ⟨layout12,accepted12⟩)
theorem complete12 : Exhausts 12 (input12.map Row.g) output12 :=
  level_sound checked12

end T17.Maps.Layers
#print axioms T17.Maps.Layers.complete12
