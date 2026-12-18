import T17.GroupRunG10SecondTies
import T17.GroupRunG10FullPhase0000
import T17.GroupRunG10FullPhase0001
import T17.GroupRunG10FullPhase0002
import T17.GroupRunG10FullPhase0003
import T17.GroupRunG10SecondPhase0004
import T17.GroupRunG10SecondPhase0005
import T17.GroupRunG10SecondPhase0006
import T17.GroupRunG10SecondPhase0007
import T17.GroupRunG10SecondPhase0008
import T17.GroupRunG10SecondPhase0009
import T17.GroupRunG10SecondPhase0010
import T17.GroupRunG10SecondPhase0011
import T17.GroupRunG10SecondPhase0012
import T17.GroupRunG10SecondPhase0013
import T17.GroupRunG10SecondPhase0014
import T17.GroupRunG10SecondPhase0015
import T17.GroupRunG10SecondPhase0016
import T17.GroupRunG10SecondPhase0017
import T17.GroupRunG10SecondPhase0018
import T17.GroupRunG10SecondPhase0019
import T17.GroupRunG10SecondPhase0020
import T17.GroupRunG10SecondPhase0021
import T17.GroupRunG10SecondPhase0022
import T17.GroupRunG10SecondPhase0023
import T17.GroupRunG10SecondPhase0024
import T17.GroupRunG10SecondPhase0025
import T17.GroupRunG10SecondPhase0026
import T17.GroupRunG10SecondPhase0027
import T17.GroupRunG10SecondPhase0028
import T17.GroupRunG10SecondPhase0029
import T17.GroupRunG10SecondPhase0030
import T17.GroupRunG10SecondPhase0031
import T17.GroupRunG10SecondPhase0032
import T17.GroupRunG10SecondPhase0033
import T17.GroupRunG10SecondPhase0034
import T17.GroupRunG10SecondPhase0035
import T17.GroupRunG10SecondPhase0036
import T17.GroupRunG10SecondPhase0037
import T17.GroupRunG10SecondPhase0038
import T17.GroupRunG10SecondPhase0039
import T17.GroupRunG10SecondPhase0040
import T17.GroupRunG10SecondPhase0041
import T17.GroupRunG10SecondPhase0042
import T17.GroupRunG10SecondPhase0043
import T17.GroupRunG10SecondPhase0044
import T17.GroupRunG10SecondPhase0045
import T17.GroupRunG10SecondPhase0046
import T17.GroupRunG10SecondPhase0047
import T17.GroupRunG10SecondPhase0048
import T17.GroupRunG10SecondPhase0049
import T17.GroupRunG10SecondPhase0050
import T17.GroupRunG10SecondPhase0051
import T17.GroupRunG10SecondPhase0052
import T17.GroupRunG10SecondPhase0053
import T17.GroupRunG10SecondPhase0054
import T17.GroupRunG10SecondPhase0055
import T17.GroupRunG10SecondPhase0056
import T17.GroupRunG10SecondPhase0057
import T17.GroupRunG10SecondPhase0058
import T17.GroupRunG10SecondPhase0059

/-! C17. A contiguous piece of the replacement forest for group 10. -/
namespace T17.GroupRun.G10.Full.Second
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0


def plan59 : Forest := .stop Phase0059.part
theorem replay59 : Speed.Ties.Replay data orbit plan59 Phase0059.s0 := .stop Phase0059.checked
theorem closed59 : Closed plan59 1 := .stop Phase0059.shape rfl

def plan58 : Forest := .next Phase0058.part plan59
theorem replay58 : Speed.Ties.Replay data orbit plan58 Phase0058.s0 := .next Phase0058.checked replay59
theorem closed58 : Closed plan58 7 := .next Phase0058.shape (by decide +kernel) closed59

def plan57 : Forest := .next Phase0057.part plan58
theorem replay57 : Speed.Ties.Replay data orbit plan57 Phase0057.s0 := .next Phase0057.checked replay58
theorem closed57 : Closed plan57 43 := .next Phase0057.shape (by decide +kernel) closed58

def plan56 : Forest := .next Phase0056.part plan57
theorem replay56 : Speed.Ties.Replay data orbit plan56 Phase0056.s0 := .next Phase0056.checked replay57
theorem closed56 : Closed plan56 53 := .next Phase0056.shape (by decide +kernel) closed57

def plan55 : Forest := .next Phase0055.part plan56
theorem replay55 : Speed.Ties.Replay data orbit plan55 Phase0055.s0 := .next Phase0055.checked replay56
theorem closed55 : Closed plan55 8 := .next Phase0055.shape (by decide +kernel) closed56

def plan54 : Forest := .next Phase0054.part plan55
theorem replay54 : Speed.Ties.Replay data orbit plan54 Phase0054.s0 := .next Phase0054.checked replay55
theorem closed54 : Closed plan54 7 := .next Phase0054.shape (by decide +kernel) closed55

def plan53 : Forest := .next Phase0053.part plan54
theorem replay53 : Speed.Ties.Replay data orbit plan53 Phase0053.s0 := .next Phase0053.checked replay54
theorem closed53 : Closed plan53 8 := .next Phase0053.shape (by decide +kernel) closed54

def plan52 : Forest := .next Phase0052.part plan53
theorem replay52 : Speed.Ties.Replay data orbit plan52 Phase0052.s0 := .next Phase0052.checked replay53
theorem closed52 : Closed plan52 30 := .next Phase0052.shape (by decide +kernel) closed53

def plan51 : Forest := .next Phase0051.part plan52
theorem replay51 : Speed.Ties.Replay data orbit plan51 Phase0051.s0 := .next Phase0051.checked replay52
theorem closed51 : Closed plan51 11 := .next Phase0051.shape (by decide +kernel) closed52

def plan50 : Forest := .next Phase0050.part plan51
theorem replay50 : Speed.Ties.Replay data orbit plan50 Phase0050.s0 := .next Phase0050.checked replay51
theorem closed50 : Closed plan50 50 := .next Phase0050.shape (by decide +kernel) closed51

def plan49 : Forest := .next Phase0049.part plan50
theorem replay49 : Speed.Ties.Replay data orbit plan49 Phase0049.s0 := .next Phase0049.checked replay50
theorem closed49 : Closed plan49 49 := .next Phase0049.shape (by decide +kernel) closed50

def plan48 : Forest := .next Phase0048.part plan49
theorem replay48 : Speed.Ties.Replay data orbit plan48 Phase0048.s0 := .next Phase0048.checked replay49
theorem closed48 : Closed plan48 9 := .next Phase0048.shape (by decide +kernel) closed49

def plan47 : Forest := .next Phase0047.part plan48
theorem replay47 : Speed.Ties.Replay data orbit plan47 Phase0047.s0 := .next Phase0047.checked replay48
theorem closed47 : Closed plan47 9 := .next Phase0047.shape (by decide +kernel) closed48

def plan46 : Forest := .next Phase0046.part plan47
theorem replay46 : Speed.Ties.Replay data orbit plan46 Phase0046.s0 := .next Phase0046.checked replay47
theorem closed46 : Closed plan46 24 := .next Phase0046.shape (by decide +kernel) closed47

def plan45 : Forest := .next Phase0045.part plan46
theorem replay45 : Speed.Ties.Replay data orbit plan45 Phase0045.s0 := .next Phase0045.checked replay46
theorem closed45 : Closed plan45 48 := .next Phase0045.shape (by decide +kernel) closed46

def plan44 : Forest := .next Phase0044.part plan45
theorem replay44 : Speed.Ties.Replay data orbit plan44 Phase0044.s0 := .next Phase0044.checked replay45
theorem closed44 : Closed plan44 27 := .next Phase0044.shape (by decide +kernel) closed45

def plan43 : Forest := .next Phase0043.part plan44
theorem replay43 : Speed.Ties.Replay data orbit plan43 Phase0043.s0 := .next Phase0043.checked replay44
theorem closed43 : Closed plan43 16 := .next Phase0043.shape (by decide +kernel) closed44

def plan42 : Forest := .next Phase0042.part plan43
theorem replay42 : Speed.Ties.Replay data orbit plan42 Phase0042.s0 := .next Phase0042.checked replay43
theorem closed42 : Closed plan42 46 := .next Phase0042.shape (by decide +kernel) closed43

def plan41 : Forest := .next Phase0041.part plan42
theorem replay41 : Speed.Ties.Replay data orbit plan41 Phase0041.s0 := .next Phase0041.checked replay42
theorem closed41 : Closed plan41 33 := .next Phase0041.shape (by decide +kernel) closed42

def plan40 : Forest := .next Phase0040.part plan41
theorem replay40 : Speed.Ties.Replay data orbit plan40 Phase0040.s0 := .next Phase0040.checked replay41
theorem closed40 : Closed plan40 48 := .next Phase0040.shape (by decide +kernel) closed41

def plan39 : Forest := .next Phase0039.part plan40
theorem replay39 : Speed.Ties.Replay data orbit plan39 Phase0039.s0 := .next Phase0039.checked replay40
theorem closed39 : Closed plan39 21 := .next Phase0039.shape (by decide +kernel) closed40

def plan38 : Forest := .next Phase0038.part plan39
theorem replay38 : Speed.Ties.Replay data orbit plan38 Phase0038.s0 := .next Phase0038.checked replay39
theorem closed38 : Closed plan38 16 := .next Phase0038.shape (by decide +kernel) closed39

def plan37 : Forest := .next Phase0037.part plan38
theorem replay37 : Speed.Ties.Replay data orbit plan37 Phase0037.s0 := .next Phase0037.checked replay38
theorem closed37 : Closed plan37 6 := .next Phase0037.shape (by decide +kernel) closed38

def plan36 : Forest := .next Phase0036.part plan37
theorem replay36 : Speed.Ties.Replay data orbit plan36 Phase0036.s0 := .next Phase0036.checked replay37
theorem closed36 : Closed plan36 23 := .next Phase0036.shape (by decide +kernel) closed37

def plan35 : Forest := .next Phase0035.part plan36
theorem replay35 : Speed.Ties.Replay data orbit plan35 Phase0035.s0 := .next Phase0035.checked replay36
theorem closed35 : Closed plan35 43 := .next Phase0035.shape (by decide +kernel) closed36

def plan34 : Forest := .next Phase0034.part plan35
theorem replay34 : Speed.Ties.Replay data orbit plan34 Phase0034.s0 := .next Phase0034.checked replay35
theorem closed34 : Closed plan34 43 := .next Phase0034.shape (by decide +kernel) closed35

def plan33 : Forest := .next Phase0033.part plan34
theorem replay33 : Speed.Ties.Replay data orbit plan33 Phase0033.s0 := .next Phase0033.checked replay34
theorem closed33 : Closed plan33 45 := .next Phase0033.shape (by decide +kernel) closed34

def plan32 : Forest := .next Phase0032.part plan33
theorem replay32 : Speed.Ties.Replay data orbit plan32 Phase0032.s0 := .next Phase0032.checked replay33
theorem closed32 : Closed plan32 28 := .next Phase0032.shape (by decide +kernel) closed33

def plan31 : Forest := .next Phase0031.part plan32
theorem replay31 : Speed.Ties.Replay data orbit plan31 Phase0031.s0 := .next Phase0031.checked replay32
theorem closed31 : Closed plan31 45 := .next Phase0031.shape (by decide +kernel) closed32

def plan30 : Forest := .next Phase0030.part plan31
theorem replay30 : Speed.Ties.Replay data orbit plan30 Phase0030.s0 := .next Phase0030.checked replay31
theorem closed30 : Closed plan30 47 := .next Phase0030.shape (by decide +kernel) closed31

def plan29 : Forest := .next Phase0029.part plan30
theorem replay29 : Speed.Ties.Replay data orbit plan29 Phase0029.s0 := .next Phase0029.checked replay30
theorem closed29 : Closed plan29 18 := .next Phase0029.shape (by decide +kernel) closed30

def plan28 : Forest := .next Phase0028.part plan29
theorem replay28 : Speed.Ties.Replay data orbit plan28 Phase0028.s0 := .next Phase0028.checked replay29
theorem closed28 : Closed plan28 8 := .next Phase0028.shape (by decide +kernel) closed29

def plan27 : Forest := .next Phase0027.part plan28
theorem replay27 : Speed.Ties.Replay data orbit plan27 Phase0027.s0 := .next Phase0027.checked replay28
theorem closed27 : Closed plan27 51 := .next Phase0027.shape (by decide +kernel) closed28

def plan26 : Forest := .next Phase0026.part plan27
theorem replay26 : Speed.Ties.Replay data orbit plan26 Phase0026.s0 := .next Phase0026.checked replay27
theorem closed26 : Closed plan26 51 := .next Phase0026.shape (by decide +kernel) closed27

def plan25 : Forest := .next Phase0025.part plan26
theorem replay25 : Speed.Ties.Replay data orbit plan25 Phase0025.s0 := .next Phase0025.checked replay26
theorem closed25 : Closed plan25 22 := .next Phase0025.shape (by decide +kernel) closed26

def plan24 : Forest := .next Phase0024.part plan25
theorem replay24 : Speed.Ties.Replay data orbit plan24 Phase0024.s0 := .next Phase0024.checked replay25
theorem closed24 : Closed plan24 45 := .next Phase0024.shape (by decide +kernel) closed25

def plan23 : Forest := .next Phase0023.part plan24
theorem replay23 : Speed.Ties.Replay data orbit plan23 Phase0023.s0 := .next Phase0023.checked replay24
theorem closed23 : Closed plan23 52 := .next Phase0023.shape (by decide +kernel) closed24

def plan22 : Forest := .next Phase0022.part plan23
theorem replay22 : Speed.Ties.Replay data orbit plan22 Phase0022.s0 := .next Phase0022.checked replay23
theorem closed22 : Closed plan22 23 := .next Phase0022.shape (by decide +kernel) closed23

def plan21 : Forest := .next Phase0021.part plan22
theorem replay21 : Speed.Ties.Replay data orbit plan21 Phase0021.s0 := .next Phase0021.checked replay22
theorem closed21 : Closed plan21 7 := .next Phase0021.shape (by decide +kernel) closed22

def plan20 : Forest := .next Phase0020.part plan21
theorem replay20 : Speed.Ties.Replay data orbit plan20 Phase0020.s0 := .next Phase0020.checked replay21
theorem closed20 : Closed plan20 9 := .next Phase0020.shape (by decide +kernel) closed21

def plan19 : Forest := .next Phase0019.part plan20
theorem replay19 : Speed.Ties.Replay data orbit plan19 Phase0019.s0 := .next Phase0019.checked replay20
theorem closed19 : Closed plan19 14 := .next Phase0019.shape (by decide +kernel) closed20

def plan18 : Forest := .next Phase0018.part plan19
theorem replay18 : Speed.Ties.Replay data orbit plan18 Phase0018.s0 := .next Phase0018.checked replay19
theorem closed18 : Closed plan18 24 := .next Phase0018.shape (by decide +kernel) closed19

def plan17 : Forest := .next Phase0017.part plan18
theorem replay17 : Speed.Ties.Replay data orbit plan17 Phase0017.s0 := .next Phase0017.checked replay18
theorem closed17 : Closed plan17 9 := .next Phase0017.shape (by decide +kernel) closed18

def plan16 : Forest := .next Phase0016.part plan17
theorem replay16 : Speed.Ties.Replay data orbit plan16 Phase0016.s0 := .next Phase0016.checked replay17
theorem closed16 : Closed plan16 6 := .next Phase0016.shape (by decide +kernel) closed17

def plan15 : Forest := .next Phase0015.part plan16
theorem replay15 : Speed.Ties.Replay data orbit plan15 Phase0015.s0 := .next Phase0015.checked replay16
theorem closed15 : Closed plan15 25 := .next Phase0015.shape (by decide +kernel) closed16

def plan14 : Forest := .next Phase0014.part plan15
theorem replay14 : Speed.Ties.Replay data orbit plan14 Phase0014.s0 := .next Phase0014.checked replay15
theorem closed14 : Closed plan14 5 := .next Phase0014.shape (by decide +kernel) closed15

def plan13 : Forest := .next Phase0013.part plan14
theorem replay13 : Speed.Ties.Replay data orbit plan13 Phase0013.s0 := .next Phase0013.checked replay14
theorem closed13 : Closed plan13 5 := .next Phase0013.shape (by decide +kernel) closed14

def plan12 : Forest := .next Phase0012.part plan13
theorem replay12 : Speed.Ties.Replay data orbit plan12 Phase0012.s0 := .next Phase0012.checked replay13
theorem closed12 : Closed plan12 9 := .next Phase0012.shape (by decide +kernel) closed13

def plan11 : Forest := .next Phase0011.part plan12
theorem replay11 : Speed.Ties.Replay data orbit plan11 Phase0011.s0 := .next Phase0011.checked replay12
theorem closed11 : Closed plan11 8 := .next Phase0011.shape (by decide +kernel) closed12

def plan10 : Forest := .next Phase0010.part plan11
theorem replay10 : Speed.Ties.Replay data orbit plan10 Phase0010.s0 := .next Phase0010.checked replay11
theorem closed10 : Closed plan10 11 := .next Phase0010.shape (by decide +kernel) closed11

def plan9 : Forest := .next Phase0009.part plan10
theorem replay9 : Speed.Ties.Replay data orbit plan9 Phase0009.s0 := .next Phase0009.checked replay10
theorem closed9 : Closed plan9 10 := .next Phase0009.shape (by decide +kernel) closed10

def plan8 : Forest := .next Phase0008.part plan9
theorem replay8 : Speed.Ties.Replay data orbit plan8 Phase0008.s0 := .next Phase0008.checked replay9
theorem closed8 : Closed plan8 46 := .next Phase0008.shape (by decide +kernel) closed9

def plan7 : Forest := .next Phase0007.part plan8
theorem replay7 : Speed.Ties.Replay data orbit plan7 Phase0007.s0 := .next Phase0007.checked replay8
theorem closed7 : Closed plan7 47 := .next Phase0007.shape (by decide +kernel) closed8

def plan6 : Forest := .next Phase0006.part plan7
theorem replay6 : Speed.Ties.Replay data orbit plan6 Phase0006.s0 := .next Phase0006.checked replay7
theorem closed6 : Closed plan6 21 := .next Phase0006.shape (by decide +kernel) closed7

def plan5 : Forest := .next Phase0005.part plan6
theorem replay5 : Speed.Ties.Replay data orbit plan5 Phase0005.s0 := .next Phase0005.checked replay6
theorem closed5 : Closed plan5 15 := .next Phase0005.shape (by decide +kernel) closed6

def plan4 : Forest := .next Phase0004.part plan5
theorem replay4 : Speed.Ties.Replay data orbit plan4 Phase0004.s0 := .next Phase0004.checked replay5
theorem closed4 : Closed plan4 41 := .next Phase0004.shape (by decide +kernel) closed5

def plan3 : Forest := .next Phase0003.part plan4
theorem replay3 : Speed.Ties.Replay data orbit plan3 (Speed.Ties.empty Phase0003.s0) := .next (Speed.Ties.of_loose (o := orbit) Phase0003.checked) replay4
theorem closed3 : Closed plan3 21 := .next Phase0003.shape (by decide +kernel) closed4

def plan2 : Forest := .next Phase0002.part plan3
theorem replay2 : Speed.Ties.Replay data orbit plan2 (Speed.Ties.empty Phase0002.s0) := .next (Speed.Ties.of_loose (o := orbit) Phase0002.checked) replay3
theorem closed2 : Closed plan2 42 := .next Phase0002.shape (by decide +kernel) closed3

def plan1 : Forest := .next Phase0001.part plan2
theorem replay1 : Speed.Ties.Replay data orbit plan1 (Speed.Ties.empty Phase0001.s0) := .next (Speed.Ties.of_loose (o := orbit) Phase0001.checked) replay2
theorem closed1 : Closed plan1 9 := .next Phase0001.shape (by decide +kernel) closed2

def plan0 : Forest := .next Phase0000.part plan1
theorem replay0 : Speed.Ties.Replay data orbit plan0 (Speed.Ties.empty Phase0000.s0) := .next (Speed.Ties.of_loose (o := orbit) Phase0000.checked) replay1
theorem closed0 : Closed plan0 1 := .next Phase0000.shape (by decide +kernel) closed1

def plan := plan0
theorem verified : Speed.Ties.Replay (source row group) orbit plan (Speed.Ties.empty [initial]) := replay0
theorem closed : Closed plan 1 := closed0
theorem actual : observed plan = ⟨60,458515,227769,1489⟩ :=
  closed.stats_eq.symm.trans (by decide +kernel)
#print axioms verified


end
end T17.GroupRun.G10.Full.Second
