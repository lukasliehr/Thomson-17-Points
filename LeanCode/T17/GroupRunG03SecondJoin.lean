import T17.GroupRunG03SecondTies
import T17.GroupRunG03FullPhase0000
import T17.GroupRunG03FullPhase0001
import T17.GroupRunG03SecondPhase0002
import T17.GroupRunG03SecondPhase0003
import T17.GroupRunG03SecondPhase0004
import T17.GroupRunG03SecondPhase0005
import T17.GroupRunG03SecondPhase0006
import T17.GroupRunG03SecondPhase0007
import T17.GroupRunG03SecondPhase0008
import T17.GroupRunG03SecondPhase0009
import T17.GroupRunG03SecondPhase0010
import T17.GroupRunG03SecondPhase0011
import T17.GroupRunG03SecondPhase0012
import T17.GroupRunG03SecondPhase0013
import T17.GroupRunG03SecondPhase0014
import T17.GroupRunG03SecondPhase0015
import T17.GroupRunG03SecondPhase0016
import T17.GroupRunG03SecondPhase0017
import T17.GroupRunG03SecondPhase0018

/-! C17. A contiguous piece of the replacement forest for group 3. -/
namespace T17.GroupRun.G03.Full.Second
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0


def plan18 : Forest := .stop Phase0018.part
theorem replay18 : Speed.Ties.Replay data orbit plan18 Phase0018.s0 := .stop Phase0018.checked
theorem closed18 : Closed plan18 8 := .stop Phase0018.shape rfl

def plan17 : Forest := .next Phase0017.part plan18
theorem replay17 : Speed.Ties.Replay data orbit plan17 Phase0017.s0 := .next Phase0017.checked replay18
theorem closed17 : Closed plan17 11 := .next Phase0017.shape (by decide +kernel) closed18

def plan16 : Forest := .next Phase0016.part plan17
theorem replay16 : Speed.Ties.Replay data orbit plan16 Phase0016.s0 := .next Phase0016.checked replay17
theorem closed16 : Closed plan16 26 := .next Phase0016.shape (by decide +kernel) closed17

def plan15 : Forest := .next Phase0015.part plan16
theorem replay15 : Speed.Ties.Replay data orbit plan15 Phase0015.s0 := .next Phase0015.checked replay16
theorem closed15 : Closed plan15 7 := .next Phase0015.shape (by decide +kernel) closed16

def plan14 : Forest := .next Phase0014.part plan15
theorem replay14 : Speed.Ties.Replay data orbit plan14 Phase0014.s0 := .next Phase0014.checked replay15
theorem closed14 : Closed plan14 6 := .next Phase0014.shape (by decide +kernel) closed15

def plan13 : Forest := .next Phase0013.part plan14
theorem replay13 : Speed.Ties.Replay data orbit plan13 Phase0013.s0 := .next Phase0013.checked replay14
theorem closed13 : Closed plan13 6 := .next Phase0013.shape (by decide +kernel) closed14

def plan12 : Forest := .next Phase0012.part plan13
theorem replay12 : Speed.Ties.Replay data orbit plan12 Phase0012.s0 := .next Phase0012.checked replay13
theorem closed12 : Closed plan12 2 := .next Phase0012.shape (by decide +kernel) closed13

def plan11 : Forest := .next Phase0011.part plan12
theorem replay11 : Speed.Ties.Replay data orbit plan11 Phase0011.s0 := .next Phase0011.checked replay12
theorem closed11 : Closed plan11 10 := .next Phase0011.shape (by decide +kernel) closed12

def plan10 : Forest := .next Phase0010.part plan11
theorem replay10 : Speed.Ties.Replay data orbit plan10 Phase0010.s0 := .next Phase0010.checked replay11
theorem closed10 : Closed plan10 5 := .next Phase0010.shape (by decide +kernel) closed11

def plan9 : Forest := .next Phase0009.part plan10
theorem replay9 : Speed.Ties.Replay data orbit plan9 Phase0009.s0 := .next Phase0009.checked replay10
theorem closed9 : Closed plan9 2 := .next Phase0009.shape (by decide +kernel) closed10

def plan8 : Forest := .next Phase0008.part plan9
theorem replay8 : Speed.Ties.Replay data orbit plan8 Phase0008.s0 := .next Phase0008.checked replay9
theorem closed8 : Closed plan8 3 := .next Phase0008.shape (by decide +kernel) closed9

def plan7 : Forest := .next Phase0007.part plan8
theorem replay7 : Speed.Ties.Replay data orbit plan7 Phase0007.s0 := .next Phase0007.checked replay8
theorem closed7 : Closed plan7 3 := .next Phase0007.shape (by decide +kernel) closed8

def plan6 : Forest := .next Phase0006.part plan7
theorem replay6 : Speed.Ties.Replay data orbit plan6 Phase0006.s0 := .next Phase0006.checked replay7
theorem closed6 : Closed plan6 4 := .next Phase0006.shape (by decide +kernel) closed7

def plan5 : Forest := .next Phase0005.part plan6
theorem replay5 : Speed.Ties.Replay data orbit plan5 Phase0005.s0 := .next Phase0005.checked replay6
theorem closed5 : Closed plan5 1 := .next Phase0005.shape (by decide +kernel) closed6

def plan4 : Forest := .next Phase0004.part plan5
theorem replay4 : Speed.Ties.Replay data orbit plan4 Phase0004.s0 := .next Phase0004.checked replay5
theorem closed4 : Closed plan4 4 := .next Phase0004.shape (by decide +kernel) closed5

def plan3 : Forest := .next Phase0003.part plan4
theorem replay3 : Speed.Ties.Replay data orbit plan3 Phase0003.s0 := .next Phase0003.checked replay4
theorem closed3 : Closed plan3 1 := .next Phase0003.shape (by decide +kernel) closed4

def plan2 : Forest := .next Phase0002.part plan3
theorem replay2 : Speed.Ties.Replay data orbit plan2 Phase0002.s0 := .next Phase0002.checked replay3
theorem closed2 : Closed plan2 8 := .next Phase0002.shape (by decide +kernel) closed3

def plan1 : Forest := .next Phase0001.part plan2
theorem replay1 : Speed.Ties.Replay data orbit plan1 (Speed.Ties.empty Phase0001.s0) := .next (Speed.Ties.of_loose (o := orbit) Phase0001.checked) replay2
theorem closed1 : Closed plan1 4 := .next Phase0001.shape (by decide +kernel) closed2

def plan0 : Forest := .next Phase0000.part plan1
theorem replay0 : Speed.Ties.Replay data orbit plan0 (Speed.Ties.empty Phase0000.s0) := .next (Speed.Ties.of_loose (o := orbit) (Loose.of_exact Phase0000.checked)) replay1
theorem closed0 : Closed plan0 1 := .next Phase0000.shape (by decide +kernel) closed1

def plan := plan0
theorem verified : Speed.Ties.Replay (source row group) orbit plan (Speed.Ties.empty [initial]) := replay0
theorem closed : Closed plan 1 := closed0
theorem actual : observed plan = ⟨19,114263,55917,1215⟩ :=
  closed.stats_eq.symm.trans (by decide +kernel)
#print axioms verified


end
end T17.GroupRun.G03.Full.Second
