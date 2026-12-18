import T17.MapWalkByList
import T17.MapWalkSubset
import T17.MapWalkTight
import T17.MapWalkFamily0
import T17.MapWalkFamily1
import T17.MapWalkFamily2
import T17.MapWalkFamily3
import T17.MapWalkFamily4
import T17.MapWalkFamily5
import T17.MapWalkFamily6
import T17.MapWalkFamily7
import T17.MapWalkFamily8
import T17.MapWalkFamily9
import T17.MapWalkFamily10
import T17.MapWalkFamily11
import T17.MapWalkFamily12
import T17.MapWalkFamily13
import T17.MapWalkFamily14
import T17.MapWalkFamily15
import T17.MapWalkFamily16
import T17.MapWalkFamily17
import T17.MapWalkFamily18
import T17.MapWalkFamily19
import T17.MapWalkFamily20
import T17.MapWalkFamily21
import T17.MapWalkFamily22
import T17.MapWalkFamily23
import T17.MapWalkFamily24
import T17.MapWalkFamily25
import T17.MapWalkFamily26
import T17.MapWalkFamily27
import T17.MapWalkFamily28
import T17.MapWalkFamily29
import T17.MapWalkFamily30
import T17.MapWalkFamily31
import T17.MapWalkFamily32
import T17.MapWalkFamily33
import T17.MapWalkFamily34
import T17.MapWalkFamily35
import T17.MapWalkFamily36
import T17.MapWalkFamily37
import T17.MapWalkFamily38
import T17.MapWalkFamily39
import T17.MapWalkFamily40
import T17.MapWalkFamily41
import T17.MapWalkFamily42
import T17.MapWalkFamily43
import T17.MapWalkFamily44
import T17.MapWalkFamily45
import T17.MapWalkFamily46
import T17.MapWalkFamily47
import T17.MapWalkFamily48
import T17.MapWalkFamily49
import T17.MapWalkFamily50
import T17.MapWalkFamily51
import T17.MapWalkFamily52
import T17.MapWalkFamily53
import T17.MapWalkFamily54
import T17.MapWalkFamily55
import T17.MapWalkFamily56
import T17.MapWalkFamily57
import T17.MapWalkFamily58
import T17.MapWalkFamily59
import T17.MapWalkFamily60
import T17.MapWalkFamily61
import T17.MapWalkFamily62
import T17.MapWalkFamily63
import T17.MapWalkFamily64
import T17.MapWalkFamily65
import T17.MapWalkFamily66
import T17.MapWalkFamily67
import T17.MapWalkFamily68
import T17.MapWalkFamily69
import T17.MapWalkFamily70
import T17.MapWalkFamily71
import T17.MapWalkFamily72
import T17.MapWalkFamily73
import T17.MapWalkFamily74
import T17.MapWalkFamily75

/-! Progress by formally proved graph replay. A missing page leaves all
of its graphs in the residual, so no external scheduler result is trusted. -/
noncomputable section
namespace T17.Maps.Walk.Family
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

private def r76 : List Graph := []
private theorem verified76 : RemainsBy familyKeys (Collection (availableTable.drop 75)) r76 := .full _
private theorem size76 : r76.length = 0 := rfl

private def r75 : List Graph := [] ++ r76
private theorem verified75 : RemainsBy familyKeys (Collection (availableTable.drop 74)) r75 :=
  RemainsBy.chapter (a := .next high74 kept74 active74 served74 trim74)
    (l := availableTable.drop 75) (xs := []) family75.finished verified76
private theorem size75 : r75.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r75,List.length_append,a,size76]

private def r74 : List Graph := [] ++ r75
private theorem verified74 : RemainsBy familyKeys (Collection (availableTable.drop 73)) r74 :=
  RemainsBy.chapter (a := .next high73 kept73 active73 served73 trim73)
    (l := availableTable.drop 74) (xs := []) family74.finished verified75
private theorem size74 : r74.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r74,List.length_append,a,size75]

private def r73 : List Graph := [] ++ r74
private theorem verified73 : RemainsBy familyKeys (Collection (availableTable.drop 72)) r73 :=
  RemainsBy.chapter (a := .next high72 kept72 active72 served72 trim72)
    (l := availableTable.drop 73) (xs := []) family73.finished verified74
private theorem size73 : r73.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r73,List.length_append,a,size74]

private def r72 : List Graph := [] ++ r73
private theorem verified72 : RemainsBy familyKeys (Collection (availableTable.drop 71)) r72 :=
  RemainsBy.chapter (a := .next high71 kept71 active71 served71 trim71)
    (l := availableTable.drop 72) (xs := []) family72.finished verified73
private theorem size72 : r72.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r72,List.length_append,a,size73]

private def r71 : List Graph := [] ++ r72
private theorem verified71 : RemainsBy familyKeys (Collection (availableTable.drop 70)) r71 :=
  RemainsBy.chapter (a := .next high70 kept70 active70 served70 trim70)
    (l := availableTable.drop 71) (xs := []) family71.finished verified72
private theorem size71 : r71.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r71,List.length_append,a,size72]

private def r70 : List Graph := [] ++ r71
private theorem verified70 : RemainsBy familyKeys (Collection (availableTable.drop 69)) r70 :=
  RemainsBy.chapter (a := .next high69 kept69 active69 served69 trim69)
    (l := availableTable.drop 70) (xs := []) family70.finished verified71
private theorem size70 : r70.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r70,List.length_append,a,size71]

private def r69 : List Graph := [] ++ r70
private theorem verified69 : RemainsBy familyKeys (Collection (availableTable.drop 68)) r69 :=
  RemainsBy.chapter (a := .next high68 kept68 active68 served68 trim68)
    (l := availableTable.drop 69) (xs := []) family69.finished verified70
private theorem size69 : r69.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r69,List.length_append,a,size70]

private def r68 : List Graph := [] ++ r69
private theorem verified68 : RemainsBy familyKeys (Collection (availableTable.drop 67)) r68 :=
  RemainsBy.chapter (a := .next high67 kept67 active67 served67 trim67)
    (l := availableTable.drop 68) (xs := []) family68.finished verified69
private theorem size68 : r68.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r68,List.length_append,a,size69]

private def r67 : List Graph := [] ++ r68
private theorem verified67 : RemainsBy familyKeys (Collection (availableTable.drop 66)) r67 :=
  RemainsBy.chapter (a := .next high66 kept66 active66 served66 trim66)
    (l := availableTable.drop 67) (xs := []) family67.finished verified68
private theorem size67 : r67.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r67,List.length_append,a,size68]

private def r66 : List Graph := [] ++ r67
private theorem verified66 : RemainsBy familyKeys (Collection (availableTable.drop 65)) r66 :=
  RemainsBy.chapter (a := .next high65 kept65 active65 served65 trim65)
    (l := availableTable.drop 66) (xs := []) family66.finished verified67
private theorem size66 : r66.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r66,List.length_append,a,size67]

private def r65 : List Graph := [] ++ r66
private theorem verified65 : RemainsBy familyKeys (Collection (availableTable.drop 64)) r65 :=
  RemainsBy.chapter (a := .next high64 kept64 active64 served64 trim64)
    (l := availableTable.drop 65) (xs := []) family65.finished verified66
private theorem size65 : r65.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r65,List.length_append,a,size66]

private def r64 : List Graph := [] ++ r65
private theorem verified64 : RemainsBy familyKeys (Collection (availableTable.drop 63)) r64 :=
  RemainsBy.chapter (a := .next high63 kept63 active63 served63 trim63)
    (l := availableTable.drop 64) (xs := []) family64.finished verified65
private theorem size64 : r64.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r64,List.length_append,a,size65]

private def r63 : List Graph := [] ++ r64
private theorem verified63 : RemainsBy familyKeys (Collection (availableTable.drop 62)) r63 :=
  RemainsBy.chapter (a := .next high62 kept62 active62 served62 trim62)
    (l := availableTable.drop 63) (xs := []) family63.finished verified64
private theorem size63 : r63.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r63,List.length_append,a,size64]

private def r62 : List Graph := [] ++ r63
private theorem verified62 : RemainsBy familyKeys (Collection (availableTable.drop 61)) r62 :=
  RemainsBy.chapter (a := .next high61 kept61 active61 served61 trim61)
    (l := availableTable.drop 62) (xs := []) family62.finished verified63
private theorem size62 : r62.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r62,List.length_append,a,size63]

private def r61 : List Graph := [] ++ r62
private theorem verified61 : RemainsBy familyKeys (Collection (availableTable.drop 60)) r61 :=
  RemainsBy.chapter (a := .next high60 kept60 active60 served60 trim60)
    (l := availableTable.drop 61) (xs := []) family61.finished verified62
private theorem size61 : r61.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r61,List.length_append,a,size62]

private def r60 : List Graph := [] ++ r61
private theorem verified60 : RemainsBy familyKeys (Collection (availableTable.drop 59)) r60 :=
  RemainsBy.chapter (a := .next high59 kept59 active59 served59 trim59)
    (l := availableTable.drop 60) (xs := []) family60.finished verified61
private theorem size60 : r60.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r60,List.length_append,a,size61]

private def r59 : List Graph := [] ++ r60
private theorem verified59 : RemainsBy familyKeys (Collection (availableTable.drop 58)) r59 :=
  RemainsBy.chapter (a := .next high58 kept58 active58 served58 trim58)
    (l := availableTable.drop 59) (xs := []) family59.finished verified60
private theorem size59 : r59.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r59,List.length_append,a,size60]

private def r58 : List Graph := [] ++ r59
private theorem verified58 : RemainsBy familyKeys (Collection (availableTable.drop 57)) r58 :=
  RemainsBy.chapter (a := .next high57 kept57 active57 served57 trim57)
    (l := availableTable.drop 58) (xs := []) family58.finished verified59
private theorem size58 : r58.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r58,List.length_append,a,size59]

private def r57 : List Graph := [] ++ r58
private theorem verified57 : RemainsBy familyKeys (Collection (availableTable.drop 56)) r57 :=
  RemainsBy.chapter (a := .next high56 kept56 active56 served56 trim56)
    (l := availableTable.drop 57) (xs := []) family57.finished verified58
private theorem size57 : r57.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r57,List.length_append,a,size58]

private def r56 : List Graph := [] ++ r57
private theorem verified56 : RemainsBy familyKeys (Collection (availableTable.drop 55)) r56 :=
  RemainsBy.chapter (a := .next high55 kept55 active55 served55 trim55)
    (l := availableTable.drop 56) (xs := []) family56.finished verified57
private theorem size56 : r56.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r56,List.length_append,a,size57]

private def r55 : List Graph := [] ++ r56
private theorem verified55 : RemainsBy familyKeys (Collection (availableTable.drop 54)) r55 :=
  RemainsBy.chapter (a := .next high54 kept54 active54 served54 trim54)
    (l := availableTable.drop 55) (xs := []) family55.finished verified56
private theorem size55 : r55.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r55,List.length_append,a,size56]

private def r54 : List Graph := [] ++ r55
private theorem verified54 : RemainsBy familyKeys (Collection (availableTable.drop 53)) r54 :=
  RemainsBy.chapter (a := .next high53 kept53 active53 served53 trim53)
    (l := availableTable.drop 54) (xs := []) family54.finished verified55
private theorem size54 : r54.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r54,List.length_append,a,size55]

private def r53 : List Graph := [] ++ r54
private theorem verified53 : RemainsBy familyKeys (Collection (availableTable.drop 52)) r53 :=
  RemainsBy.chapter (a := .next high52 kept52 active52 served52 trim52)
    (l := availableTable.drop 53) (xs := []) family53.finished verified54
private theorem size53 : r53.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r53,List.length_append,a,size54]

private def r52 : List Graph := [] ++ r53
private theorem verified52 : RemainsBy familyKeys (Collection (availableTable.drop 51)) r52 :=
  RemainsBy.chapter (a := .next high51 kept51 active51 served51 trim51)
    (l := availableTable.drop 52) (xs := []) family52.finished verified53
private theorem size52 : r52.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r52,List.length_append,a,size53]

private def r51 : List Graph := [] ++ r52
private theorem verified51 : RemainsBy familyKeys (Collection (availableTable.drop 50)) r51 :=
  RemainsBy.chapter (a := .next high50 kept50 active50 served50 trim50)
    (l := availableTable.drop 51) (xs := []) family51.finished verified52
private theorem size51 : r51.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r51,List.length_append,a,size52]

private def r50 : List Graph := [] ++ r51
private theorem verified50 : RemainsBy familyKeys (Collection (availableTable.drop 49)) r50 :=
  RemainsBy.chapter (a := .next high49 kept49 active49 served49 trim49)
    (l := availableTable.drop 50) (xs := []) family50.finished verified51
private theorem size50 : r50.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r50,List.length_append,a,size51]

private def r49 : List Graph := [] ++ r50
private theorem verified49 : RemainsBy familyKeys (Collection (availableTable.drop 48)) r49 :=
  RemainsBy.chapter (a := .next high48 kept48 active48 served48 trim48)
    (l := availableTable.drop 49) (xs := []) family49.finished verified50
private theorem size49 : r49.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r49,List.length_append,a,size50]

private def r48 : List Graph := [] ++ r49
private theorem verified48 : RemainsBy familyKeys (Collection (availableTable.drop 47)) r48 :=
  RemainsBy.chapter (a := .next high47 kept47 active47 served47 trim47)
    (l := availableTable.drop 48) (xs := []) family48.finished verified49
private theorem size48 : r48.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r48,List.length_append,a,size49]

private def r47 : List Graph := [] ++ r48
private theorem verified47 : RemainsBy familyKeys (Collection (availableTable.drop 46)) r47 :=
  RemainsBy.chapter (a := .next high46 kept46 active46 served46 trim46)
    (l := availableTable.drop 47) (xs := []) family47.finished verified48
private theorem size47 : r47.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r47,List.length_append,a,size48]

private def r46 : List Graph := [] ++ r47
private theorem verified46 : RemainsBy familyKeys (Collection (availableTable.drop 45)) r46 :=
  RemainsBy.chapter (a := .next high45 kept45 active45 served45 trim45)
    (l := availableTable.drop 46) (xs := []) family46.finished verified47
private theorem size46 : r46.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r46,List.length_append,a,size47]

private def r45 : List Graph := [] ++ r46
private theorem verified45 : RemainsBy familyKeys (Collection (availableTable.drop 44)) r45 :=
  RemainsBy.chapter (a := .next high44 kept44 active44 served44 trim44)
    (l := availableTable.drop 45) (xs := []) family45.finished verified46
private theorem size45 : r45.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r45,List.length_append,a,size46]

private def r44 : List Graph := [] ++ r45
private theorem verified44 : RemainsBy familyKeys (Collection (availableTable.drop 43)) r44 :=
  RemainsBy.chapter (a := .next high43 kept43 active43 served43 trim43)
    (l := availableTable.drop 44) (xs := []) family44.finished verified45
private theorem size44 : r44.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r44,List.length_append,a,size45]

private def r43 : List Graph := [] ++ r44
private theorem verified43 : RemainsBy familyKeys (Collection (availableTable.drop 42)) r43 :=
  RemainsBy.chapter (a := .next high42 kept42 active42 served42 trim42)
    (l := availableTable.drop 43) (xs := []) family43.finished verified44
private theorem size43 : r43.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r43,List.length_append,a,size44]

private def r42 : List Graph := [] ++ r43
private theorem verified42 : RemainsBy familyKeys (Collection (availableTable.drop 41)) r42 :=
  RemainsBy.chapter (a := .next high41 kept41 active41 served41 trim41)
    (l := availableTable.drop 42) (xs := []) family42.finished verified43
private theorem size42 : r42.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r42,List.length_append,a,size43]

private def r41 : List Graph := [] ++ r42
private theorem verified41 : RemainsBy familyKeys (Collection (availableTable.drop 40)) r41 :=
  RemainsBy.chapter (a := .next high40 kept40 active40 served40 trim40)
    (l := availableTable.drop 41) (xs := []) family41.finished verified42
private theorem size41 : r41.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r41,List.length_append,a,size42]

private def r40 : List Graph := [] ++ r41
private theorem verified40 : RemainsBy familyKeys (Collection (availableTable.drop 39)) r40 :=
  RemainsBy.chapter (a := .next high39 kept39 active39 served39 trim39)
    (l := availableTable.drop 40) (xs := []) family40.finished verified41
private theorem size40 : r40.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r40,List.length_append,a,size41]

private def r39 : List Graph := [] ++ r40
private theorem verified39 : RemainsBy familyKeys (Collection (availableTable.drop 38)) r39 :=
  RemainsBy.chapter (a := .next high38 kept38 active38 served38 trim38)
    (l := availableTable.drop 39) (xs := []) family39.finished verified40
private theorem size39 : r39.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r39,List.length_append,a,size40]

private def r38 : List Graph := [] ++ r39
private theorem verified38 : RemainsBy familyKeys (Collection (availableTable.drop 37)) r38 :=
  RemainsBy.chapter (a := .next high37 kept37 active37 served37 trim37)
    (l := availableTable.drop 38) (xs := []) family38.finished verified39
private theorem size38 : r38.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r38,List.length_append,a,size39]

private def r37 : List Graph := [] ++ r38
private theorem verified37 : RemainsBy familyKeys (Collection (availableTable.drop 36)) r37 :=
  RemainsBy.chapter (a := .next high36 kept36 active36 served36 trim36)
    (l := availableTable.drop 37) (xs := []) family37.finished verified38
private theorem size37 : r37.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r37,List.length_append,a,size38]

private def r36 : List Graph := [] ++ r37
private theorem verified36 : RemainsBy familyKeys (Collection (availableTable.drop 35)) r36 :=
  RemainsBy.chapter (a := .next high35 kept35 active35 served35 trim35)
    (l := availableTable.drop 36) (xs := []) family36.finished verified37
private theorem size36 : r36.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r36,List.length_append,a,size37]

private def r35 : List Graph := [] ++ r36
private theorem verified35 : RemainsBy familyKeys (Collection (availableTable.drop 34)) r35 :=
  RemainsBy.chapter (a := .next high34 kept34 active34 served34 trim34)
    (l := availableTable.drop 35) (xs := []) family35.finished verified36
private theorem size35 : r35.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r35,List.length_append,a,size36]

private def r34 : List Graph := [] ++ r35
private theorem verified34 : RemainsBy familyKeys (Collection (availableTable.drop 33)) r34 :=
  RemainsBy.chapter (a := .next high33 kept33 active33 served33 trim33)
    (l := availableTable.drop 34) (xs := []) family34.finished verified35
private theorem size34 : r34.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r34,List.length_append,a,size35]

private def r33 : List Graph := [] ++ r34
private theorem verified33 : RemainsBy familyKeys (Collection (availableTable.drop 32)) r33 :=
  RemainsBy.chapter (a := .next high32 kept32 active32 served32 trim32)
    (l := availableTable.drop 33) (xs := []) family33.finished verified34
private theorem size33 : r33.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r33,List.length_append,a,size34]

private def r32 : List Graph := [] ++ r33
private theorem verified32 : RemainsBy familyKeys (Collection (availableTable.drop 31)) r32 :=
  RemainsBy.chapter (a := .next high31 kept31 active31 served31 trim31)
    (l := availableTable.drop 32) (xs := []) family32.finished verified33
private theorem size32 : r32.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r32,List.length_append,a,size33]

private def r31 : List Graph := [] ++ r32
private theorem verified31 : RemainsBy familyKeys (Collection (availableTable.drop 30)) r31 :=
  RemainsBy.chapter (a := .next high30 kept30 active30 served30 trim30)
    (l := availableTable.drop 31) (xs := []) family31.finished verified32
private theorem size31 : r31.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r31,List.length_append,a,size32]

private def r30 : List Graph := [] ++ r31
private theorem verified30 : RemainsBy familyKeys (Collection (availableTable.drop 29)) r30 :=
  RemainsBy.chapter (a := .next high29 kept29 active29 served29 trim29)
    (l := availableTable.drop 30) (xs := []) family30.finished verified31
private theorem size30 : r30.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r30,List.length_append,a,size31]

private def r29 : List Graph := [] ++ r30
private theorem verified29 : RemainsBy familyKeys (Collection (availableTable.drop 28)) r29 :=
  RemainsBy.chapter (a := .next high28 kept28 active28 served28 trim28)
    (l := availableTable.drop 29) (xs := []) family29.finished verified30
private theorem size29 : r29.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r29,List.length_append,a,size30]

private def r28 : List Graph := [] ++ r29
private theorem verified28 : RemainsBy familyKeys (Collection (availableTable.drop 27)) r28 :=
  RemainsBy.chapter (a := .next high27 kept27 active27 served27 trim27)
    (l := availableTable.drop 28) (xs := []) family28.finished verified29
private theorem size28 : r28.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r28,List.length_append,a,size29]

private def r27 : List Graph := [] ++ r28
private theorem verified27 : RemainsBy familyKeys (Collection (availableTable.drop 26)) r27 :=
  RemainsBy.chapter (a := .next high26 kept26 active26 served26 trim26)
    (l := availableTable.drop 27) (xs := []) family27.finished verified28
private theorem size27 : r27.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r27,List.length_append,a,size28]

private def r26 : List Graph := [] ++ r27
private theorem verified26 : RemainsBy familyKeys (Collection (availableTable.drop 25)) r26 :=
  RemainsBy.chapter (a := .next high25 kept25 active25 served25 trim25)
    (l := availableTable.drop 26) (xs := []) family26.finished verified27
private theorem size26 : r26.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r26,List.length_append,a,size27]

private def r25 : List Graph := [] ++ r26
private theorem verified25 : RemainsBy familyKeys (Collection (availableTable.drop 24)) r25 :=
  RemainsBy.chapter (a := .next high24 kept24 active24 served24 trim24)
    (l := availableTable.drop 25) (xs := []) family25.finished verified26
private theorem size25 : r25.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r25,List.length_append,a,size26]

private def r24 : List Graph := [] ++ r25
private theorem verified24 : RemainsBy familyKeys (Collection (availableTable.drop 23)) r24 :=
  RemainsBy.chapter (a := .next high23 kept23 active23 served23 trim23)
    (l := availableTable.drop 24) (xs := []) family24.finished verified25
private theorem size24 : r24.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r24,List.length_append,a,size25]

private def r23 : List Graph := [] ++ r24
private theorem verified23 : RemainsBy familyKeys (Collection (availableTable.drop 22)) r23 :=
  RemainsBy.chapter (a := .next high22 kept22 active22 served22 trim22)
    (l := availableTable.drop 23) (xs := []) family23.finished verified24
private theorem size23 : r23.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r23,List.length_append,a,size24]

private def r22 : List Graph := [] ++ r23
private theorem verified22 : RemainsBy familyKeys (Collection (availableTable.drop 21)) r22 :=
  RemainsBy.chapter (a := .next high21 kept21 active21 served21 trim21)
    (l := availableTable.drop 22) (xs := []) family22.finished verified23
private theorem size22 : r22.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r22,List.length_append,a,size23]

private def r21 : List Graph := [] ++ r22
private theorem verified21 : RemainsBy familyKeys (Collection (availableTable.drop 20)) r21 :=
  RemainsBy.chapter (a := .next high20 kept20 active20 served20 trim20)
    (l := availableTable.drop 21) (xs := []) family21.finished verified22
private theorem size21 : r21.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r21,List.length_append,a,size22]

private def r20 : List Graph := [] ++ r21
private theorem verified20 : RemainsBy familyKeys (Collection (availableTable.drop 19)) r20 :=
  RemainsBy.chapter (a := .next high19 kept19 active19 served19 trim19)
    (l := availableTable.drop 20) (xs := []) family20.finished verified21
private theorem size20 : r20.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r20,List.length_append,a,size21]

private def r19 : List Graph := [] ++ r20
private theorem verified19 : RemainsBy familyKeys (Collection (availableTable.drop 18)) r19 :=
  RemainsBy.chapter (a := .next high18 kept18 active18 served18 trim18)
    (l := availableTable.drop 19) (xs := []) family19.finished verified20
private theorem size19 : r19.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r19,List.length_append,a,size20]

private def r18 : List Graph := [] ++ r19
private theorem verified18 : RemainsBy familyKeys (Collection (availableTable.drop 17)) r18 :=
  RemainsBy.chapter (a := .next high17 kept17 active17 served17 trim17)
    (l := availableTable.drop 18) (xs := []) family18.finished verified19
private theorem size18 : r18.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r18,List.length_append,a,size19]

private def r17 : List Graph := [] ++ r18
private theorem verified17 : RemainsBy familyKeys (Collection (availableTable.drop 16)) r17 :=
  RemainsBy.chapter (a := .next high16 kept16 active16 served16 trim16)
    (l := availableTable.drop 17) (xs := []) family17.finished verified18
private theorem size17 : r17.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r17,List.length_append,a,size18]

private def r16 : List Graph := [] ++ r17
private theorem verified16 : RemainsBy familyKeys (Collection (availableTable.drop 15)) r16 :=
  RemainsBy.chapter (a := .next high15 kept15 active15 served15 trim15)
    (l := availableTable.drop 16) (xs := []) family16.finished verified17
private theorem size16 : r16.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r16,List.length_append,a,size17]

private def r15 : List Graph := [] ++ r16
private theorem verified15 : RemainsBy familyKeys (Collection (availableTable.drop 14)) r15 :=
  RemainsBy.chapter (a := .next high14 kept14 active14 served14 trim14)
    (l := availableTable.drop 15) (xs := []) family15.finished verified16
private theorem size15 : r15.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r15,List.length_append,a,size16]

private def r14 : List Graph := [] ++ r15
private theorem verified14 : RemainsBy familyKeys (Collection (availableTable.drop 13)) r14 :=
  RemainsBy.chapter (a := .next high13 kept13 active13 served13 trim13)
    (l := availableTable.drop 14) (xs := []) family14.finished verified15
private theorem size14 : r14.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r14,List.length_append,a,size15]

private def r13 : List Graph := [] ++ r14
private theorem verified13 : RemainsBy familyKeys (Collection (availableTable.drop 12)) r13 :=
  RemainsBy.chapter (a := .next high12 kept12 active12 served12 trim12)
    (l := availableTable.drop 13) (xs := []) family13.finished verified14
private theorem size13 : r13.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r13,List.length_append,a,size14]

private def r12 : List Graph := [] ++ r13
private theorem verified12 : RemainsBy familyKeys (Collection (availableTable.drop 11)) r12 :=
  RemainsBy.chapter (a := .next high11 kept11 active11 served11 trim11)
    (l := availableTable.drop 12) (xs := []) family12.finished verified13
private theorem size12 : r12.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r12,List.length_append,a,size13]

private def r11 : List Graph := [] ++ r12
private theorem verified11 : RemainsBy familyKeys (Collection (availableTable.drop 10)) r11 :=
  RemainsBy.chapter (a := .next high10 kept10 active10 served10 trim10)
    (l := availableTable.drop 11) (xs := []) family11.finished verified12
private theorem size11 : r11.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r11,List.length_append,a,size12]

private def r10 : List Graph := [] ++ r11
private theorem verified10 : RemainsBy familyKeys (Collection (availableTable.drop 9)) r10 :=
  RemainsBy.chapter (a := .next high9 kept9 active9 served9 trim9)
    (l := availableTable.drop 10) (xs := []) family10.finished verified11
private theorem size10 : r10.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r10,List.length_append,a,size11]

private def r9 : List Graph := [] ++ r10
private theorem verified9 : RemainsBy familyKeys (Collection (availableTable.drop 8)) r9 :=
  RemainsBy.chapter (a := .next high8 kept8 active8 served8 trim8)
    (l := availableTable.drop 9) (xs := []) family9.finished verified10
private theorem size9 : r9.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r9,List.length_append,a,size10]

private def r8 : List Graph := [] ++ r9
private theorem verified8 : RemainsBy familyKeys (Collection (availableTable.drop 7)) r8 :=
  RemainsBy.chapter (a := .next high7 kept7 active7 served7 trim7)
    (l := availableTable.drop 8) (xs := []) family8.finished verified9
private theorem size8 : r8.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r8,List.length_append,a,size9]

private def r7 : List Graph := [] ++ r8
private theorem verified7 : RemainsBy familyKeys (Collection (availableTable.drop 6)) r7 :=
  RemainsBy.chapter (a := .next high6 kept6 active6 served6 trim6)
    (l := availableTable.drop 7) (xs := []) family7.finished verified8
private theorem size7 : r7.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r7,List.length_append,a,size8]

private def r6 : List Graph := [] ++ r7
private theorem verified6 : RemainsBy familyKeys (Collection (availableTable.drop 5)) r6 :=
  RemainsBy.chapter (a := .next high5 kept5 active5 served5 trim5)
    (l := availableTable.drop 6) (xs := []) family6.finished verified7
private theorem size6 : r6.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r6,List.length_append,a,size7]

private def r5 : List Graph := [] ++ r6
private theorem verified5 : RemainsBy familyKeys (Collection (availableTable.drop 4)) r5 :=
  RemainsBy.chapter (a := .next high4 kept4 active4 served4 trim4)
    (l := availableTable.drop 5) (xs := []) family5.finished verified6
private theorem size5 : r5.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r5,List.length_append,a,size6]

private def r4 : List Graph := [] ++ r5
private theorem verified4 : RemainsBy familyKeys (Collection (availableTable.drop 3)) r4 :=
  RemainsBy.chapter (a := .next high3 kept3 active3 served3 trim3)
    (l := availableTable.drop 4) (xs := []) family4.finished verified5
private theorem size4 : r4.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r4,List.length_append,a,size5]

private def r3 : List Graph := [] ++ r4
private theorem verified3 : RemainsBy familyKeys (Collection (availableTable.drop 2)) r3 :=
  RemainsBy.chapter (a := .next high2 kept2 active2 served2 trim2)
    (l := availableTable.drop 3) (xs := []) family3.finished verified4
private theorem size3 : r3.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r3,List.length_append,a,size4]

private def r2 : List Graph := [] ++ r3
private theorem verified2 : RemainsBy familyKeys (Collection (availableTable.drop 1)) r2 :=
  RemainsBy.chapter (a := .next high1 kept1 active1 served1 trim1)
    (l := availableTable.drop 2) (xs := []) family2.finished verified3
private theorem size2 : r2.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r2,List.length_append,a,size3]

private def r1 : List Graph := [] ++ r2
private theorem verified1 : RemainsBy familyKeys (Collection (availableTable.drop 0)) r1 :=
  RemainsBy.chapter (a := .next high0 kept0 active0 served0 trim0)
    (l := availableTable.drop 1) (xs := []) family1.finished verified2
private theorem size1 : r1.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [r1,List.length_append,a,size2]

def remaining : List Graph := [] ++ r1

theorem chapter_reduction : RemainsBy familyKeys (listed availableTable) remaining :=
  RemainsBy.total (xs := []) family0.finished verified1

theorem remaining_length : remaining.length = 0 := by
  have a : ([] : List Graph).length = 0 := rfl
  rw [remaining,List.length_append,a,size1]

theorem remaining_complete (r : ReachesBy (fun g => g ∈ remaining) familyKeys) :
    ReachesBy Pruned familyKeys :=
  (ReachesBy.ofList availableTable_eq (chapter_reduction.transfer r)).addSecond

theorem reverse_checked : ReachesBy Pruned familyKeys :=
  remaining_complete (by
    intro g hg
    rw [List.eq_nil_of_length_eq_zero remaining_length] at hg
    exact False.elim (List.not_mem_nil hg))

end T17.Maps.Walk.Family
#print axioms T17.Maps.Walk.Family.remaining_complete
#print axioms T17.Maps.Walk.Family.remaining_length
#print axioms T17.Maps.Walk.Family.reverse_checked
