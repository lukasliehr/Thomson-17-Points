import T17.PackedV34_00
import T17.PackedV34_01
import T17.PackedV34_02
import T17.PackedV34_03
import T17.PackedV34_04
import T17.PackedV34_05
import T17.PackedV34_06
import T17.PackedV34_07
import T17.PackedV34_08
import T17.PackedV34_09
import T17.PackedV34_10
import T17.PackedV34_11
import T17.PackedV34_12
import T17.PackedV34_13
import T17.PackedV34_14
import T17.PackedV34_15
import T17.PackedV34_16
import T17.PackedV34_17
import T17.PackedV34_18
import T17.PackedV34_19
import T17.PackedV34_20
import T17.PackedV34_21
import T17.PackedV34_22
import T17.PackedV34_23
import T17.PackedV34_24
import T17.PackedV34_25
import T17.PackedV34_26
import T17.PackedV34_27
import T17.PackedV34_28
import T17.PackedV34_29
import T17.PackedV34_30
import T17.PackedV34_31
import T17.PackedV34_32
import T17.PackedV34_33
import T17.PackedV34_34
import T17.PackedV34_35
import T17.PackedV34_36
import T17.PackedV34_37
import T17.PackedV34_38
import T17.PackedV34_39
import T17.PackedV34_40
import T17.PackedV34_41
import T17.PackedV34_42
import T17.PackedV34_43
import T17.PackedV34_44
import T17.PackedV34_45
import T17.PackedV34_46
import T17.PackedV34_47
import T17.PackedV34_48
import T17.PackedV34_49
import T17.PackedV34_50
import T17.PackedV34_51
import T17.PackedV34_52
import T17.PackedV34_53
import T17.PackedV34_54
import T17.PackedV34_55
import T17.PackedV34_56
import T17.PackedV34_57
import T17.PackedV34_58
import T17.PackedV34Fast
namespace T17.V34Batch
open T17.Trees
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

theorem join_ok (s t : List (Op ℕ)) (hs : s.all good = true) (ht : t.all good = true) :
    (s ++ t).all good = true :=
  (List.all_append ..).trans ((Bool.and_eq_true ..).mpr ⟨hs, ht⟩)

def tail57 := batch57 ++ batch58
theorem checked57 : tail57.all good = true :=
  join_ok batch57 batch58 accepted57 accepted58

def tail56 := batch56 ++ tail57
theorem checked56 : tail56.all good = true :=
  join_ok batch56 tail57 accepted56 checked57

def tail55 := batch55 ++ tail56
theorem checked55 : tail55.all good = true :=
  join_ok batch55 tail56 accepted55 checked56

def tail54 := batch54 ++ tail55
theorem checked54 : tail54.all good = true :=
  join_ok batch54 tail55 accepted54 checked55

def tail53 := batch53 ++ tail54
theorem checked53 : tail53.all good = true :=
  join_ok batch53 tail54 accepted53 checked54

def tail52 := batch52 ++ tail53
theorem checked52 : tail52.all good = true :=
  join_ok batch52 tail53 accepted52 checked53

def tail51 := batch51 ++ tail52
theorem checked51 : tail51.all good = true :=
  join_ok batch51 tail52 accepted51 checked52

def tail50 := batch50 ++ tail51
theorem checked50 : tail50.all good = true :=
  join_ok batch50 tail51 accepted50 checked51

def tail49 := batch49 ++ tail50
theorem checked49 : tail49.all good = true :=
  join_ok batch49 tail50 accepted49 checked50

def tail48 := batch48 ++ tail49
theorem checked48 : tail48.all good = true :=
  join_ok batch48 tail49 accepted48 checked49

def tail47 := batch47 ++ tail48
theorem checked47 : tail47.all good = true :=
  join_ok batch47 tail48 accepted47 checked48

def tail46 := batch46 ++ tail47
theorem checked46 : tail46.all good = true :=
  join_ok batch46 tail47 accepted46 checked47

def tail45 := batch45 ++ tail46
theorem checked45 : tail45.all good = true :=
  join_ok batch45 tail46 accepted45 checked46

def tail44 := batch44 ++ tail45
theorem checked44 : tail44.all good = true :=
  join_ok batch44 tail45 accepted44 checked45

def tail43 := batch43 ++ tail44
theorem checked43 : tail43.all good = true :=
  join_ok batch43 tail44 accepted43 checked44

def tail42 := batch42 ++ tail43
theorem checked42 : tail42.all good = true :=
  join_ok batch42 tail43 accepted42 checked43

def tail41 := batch41 ++ tail42
theorem checked41 : tail41.all good = true :=
  join_ok batch41 tail42 accepted41 checked42

def tail40 := batch40 ++ tail41
theorem checked40 : tail40.all good = true :=
  join_ok batch40 tail41 accepted40 checked41

def tail39 := batch39 ++ tail40
theorem checked39 : tail39.all good = true :=
  join_ok batch39 tail40 accepted39 checked40

def tail38 := batch38 ++ tail39
theorem checked38 : tail38.all good = true :=
  join_ok batch38 tail39 accepted38 checked39

def tail37 := batch37 ++ tail38
theorem checked37 : tail37.all good = true :=
  join_ok batch37 tail38 accepted37 checked38

def tail36 := batch36 ++ tail37
theorem checked36 : tail36.all good = true :=
  join_ok batch36 tail37 accepted36 checked37

def tail35 := batch35 ++ tail36
theorem checked35 : tail35.all good = true :=
  join_ok batch35 tail36 accepted35 checked36

def tail34 := batch34 ++ tail35
theorem checked34 : tail34.all good = true :=
  join_ok batch34 tail35 accepted34 checked35

def tail33 := batch33 ++ tail34
theorem checked33 : tail33.all good = true :=
  join_ok batch33 tail34 accepted33 checked34

def tail32 := batch32 ++ tail33
theorem checked32 : tail32.all good = true :=
  join_ok batch32 tail33 accepted32 checked33

def tail31 := batch31 ++ tail32
theorem checked31 : tail31.all good = true :=
  join_ok batch31 tail32 accepted31 checked32

def tail30 := batch30 ++ tail31
theorem checked30 : tail30.all good = true :=
  join_ok batch30 tail31 accepted30 checked31

def tail29 := batch29 ++ tail30
theorem checked29 : tail29.all good = true :=
  join_ok batch29 tail30 accepted29 checked30

def tail28 := batch28 ++ tail29
theorem checked28 : tail28.all good = true :=
  join_ok batch28 tail29 accepted28 checked29

def tail27 := batch27 ++ tail28
theorem checked27 : tail27.all good = true :=
  join_ok batch27 tail28 accepted27 checked28

def tail26 := batch26 ++ tail27
theorem checked26 : tail26.all good = true :=
  join_ok batch26 tail27 accepted26 checked27

def tail25 := batch25 ++ tail26
theorem checked25 : tail25.all good = true :=
  join_ok batch25 tail26 accepted25 checked26

def tail24 := batch24 ++ tail25
theorem checked24 : tail24.all good = true :=
  join_ok batch24 tail25 accepted24 checked25

def tail23 := batch23 ++ tail24
theorem checked23 : tail23.all good = true :=
  join_ok batch23 tail24 accepted23 checked24

def tail22 := batch22 ++ tail23
theorem checked22 : tail22.all good = true :=
  join_ok batch22 tail23 accepted22 checked23

def tail21 := batch21 ++ tail22
theorem checked21 : tail21.all good = true :=
  join_ok batch21 tail22 accepted21 checked22

def tail20 := batch20 ++ tail21
theorem checked20 : tail20.all good = true :=
  join_ok batch20 tail21 accepted20 checked21

def tail19 := batch19 ++ tail20
theorem checked19 : tail19.all good = true :=
  join_ok batch19 tail20 accepted19 checked20

def tail18 := batch18 ++ tail19
theorem checked18 : tail18.all good = true :=
  join_ok batch18 tail19 accepted18 checked19

def tail17 := batch17 ++ tail18
theorem checked17 : tail17.all good = true :=
  join_ok batch17 tail18 accepted17 checked18

def tail16 := batch16 ++ tail17
theorem checked16 : tail16.all good = true :=
  join_ok batch16 tail17 accepted16 checked17

def tail15 := batch15 ++ tail16
theorem checked15 : tail15.all good = true :=
  join_ok batch15 tail16 accepted15 checked16

def tail14 := batch14 ++ tail15
theorem checked14 : tail14.all good = true :=
  join_ok batch14 tail15 accepted14 checked15

def tail13 := batch13 ++ tail14
theorem checked13 : tail13.all good = true :=
  join_ok batch13 tail14 accepted13 checked14

def tail12 := batch12 ++ tail13
theorem checked12 : tail12.all good = true :=
  join_ok batch12 tail13 accepted12 checked13

def tail11 := batch11 ++ tail12
theorem checked11 : tail11.all good = true :=
  join_ok batch11 tail12 accepted11 checked12

def tail10 := batch10 ++ tail11
theorem checked10 : tail10.all good = true :=
  join_ok batch10 tail11 accepted10 checked11

def tail09 := batch09 ++ tail10
theorem checked09 : tail09.all good = true :=
  join_ok batch09 tail10 accepted09 checked10

def tail08 := batch08 ++ tail09
theorem checked08 : tail08.all good = true :=
  join_ok batch08 tail09 accepted08 checked09

def tail07 := batch07 ++ tail08
theorem checked07 : tail07.all good = true :=
  join_ok batch07 tail08 accepted07 checked08

def tail06 := batch06 ++ tail07
theorem checked06 : tail06.all good = true :=
  join_ok batch06 tail07 accepted06 checked07

def tail05 := batch05 ++ tail06
theorem checked05 : tail05.all good = true :=
  join_ok batch05 tail06 accepted05 checked06

def tail04 := batch04 ++ tail05
theorem checked04 : tail04.all good = true :=
  join_ok batch04 tail05 accepted04 checked05

def tail03 := batch03 ++ tail04
theorem checked03 : tail03.all good = true :=
  join_ok batch03 tail04 accepted03 checked04

def tail02 := batch02 ++ tail03
theorem checked02 : tail02.all good = true :=
  join_ok batch02 tail03 accepted02 checked03

def tail01 := batch01 ++ tail02
theorem checked01 : tail01.all good = true :=
  join_ok batch01 tail02 accepted01 checked02

def tail00 := batch00 ++ tail01
theorem checked00 : tail00.all good = true :=
  join_ok batch00 tail01 accepted00 checked01

def stream := tail00
theorem prices : stream.all good = true := checked00

theorem fastPass : fast stream [initial] = true := by decide +kernel

theorem matchesTree :
    (run (ordinary same) false stream [full]).any List.isEmpty = true :=
  fast_root fastPass

theorem excludes {Y : Config} {g : Grid} (hy : admissible Y)
    (hA : Packed.Table.Sound table g) (hb : Contains g (Packed.chords Y) full) :
    U < energy Y :=
  verified_bound hy hA hb prices matchesTree

end T17.V34Batch
