import T17.MapGroup15_000
import T17.MapGroup15_001
import T17.MapGroup15_002
import T17.MapGroup15_003
import T17.MapGroup15_004
import T17.MapGroup15_005
import T17.MapGroup15_006
import T17.MapGroup15_007
import T17.MapGroup15_008
import T17.MapGroup15_009
import T17.MapGroup15_010
import T17.MapGroup15_011
import T17.MapGroup15_012
import T17.MapGroup15_013
import T17.MapGroup15_014
import T17.MapGroup15_015
import T17.MapGroup15_016
import T17.MapGroup15_017
import T17.MapGroup15_018
import T17.MapGroup15_019
import T17.MapGroup15_020
import T17.MapGroup15_021
import T17.MapGroup15_022
import T17.MapGroup15_023
import T17.MapGroup15_024
import T17.MapGroup15_025
import T17.MapGroup15_026
import T17.MapGroup15_027
import T17.MapGroup15_028
import T17.MapGroup15_029
import T17.MapGroup15_030
import T17.MapGroup15_031
import T17.MapGroup15_032
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
open Group15
def input15 : List Row := (((((inputsGroup15_0 ++ inputsGroup15_1) ++ (inputsGroup15_2 ++ inputsGroup15_3)) ++ ((inputsGroup15_4 ++ inputsGroup15_5) ++ (inputsGroup15_6 ++ inputsGroup15_7))) ++ (((inputsGroup15_8 ++ inputsGroup15_9) ++ (inputsGroup15_10 ++ inputsGroup15_11)) ++ ((inputsGroup15_12 ++ inputsGroup15_13) ++ (inputsGroup15_14 ++ inputsGroup15_15)))) ++ ((((inputsGroup15_16 ++ inputsGroup15_17) ++ (inputsGroup15_18 ++ inputsGroup15_19)) ++ ((inputsGroup15_20 ++ inputsGroup15_21) ++ (inputsGroup15_22 ++ inputsGroup15_23))) ++ (((inputsGroup15_24 ++ inputsGroup15_25) ++ (inputsGroup15_26 ++ inputsGroup15_27)) ++ ((inputsGroup15_28 ++ inputsGroup15_29) ++ (inputsGroup15_30 ++ (inputsGroup15_31 ++ inputsGroup15_32))))))
theorem mixed15 : ∀ t ∈ input15, accepted table15 15 t := (byAppend (byAppend (byAppend (byAppend (byAppend vinputsGroup15_0 vinputsGroup15_1) (byAppend vinputsGroup15_2 vinputsGroup15_3)) (byAppend (byAppend vinputsGroup15_4 vinputsGroup15_5) (byAppend vinputsGroup15_6 vinputsGroup15_7))) (byAppend (byAppend (byAppend vinputsGroup15_8 vinputsGroup15_9) (byAppend vinputsGroup15_10 vinputsGroup15_11)) (byAppend (byAppend vinputsGroup15_12 vinputsGroup15_13) (byAppend vinputsGroup15_14 vinputsGroup15_15)))) (byAppend (byAppend (byAppend (byAppend vinputsGroup15_16 vinputsGroup15_17) (byAppend vinputsGroup15_18 vinputsGroup15_19)) (byAppend (byAppend vinputsGroup15_20 vinputsGroup15_21) (byAppend vinputsGroup15_22 vinputsGroup15_23))) (byAppend (byAppend (byAppend vinputsGroup15_24 vinputsGroup15_25) (byAppend vinputsGroup15_26 vinputsGroup15_27)) (byAppend (byAppend vinputsGroup15_28 vinputsGroup15_29) (byAppend vinputsGroup15_30 (byAppend vinputsGroup15_31 vinputsGroup15_32))))))
end T17.Maps.Layers
