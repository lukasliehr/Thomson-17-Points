import T17.TreeE31Part000
import T17.TreeE31Part001
import T17.TreeE31Part002
import T17.TreeE31Part003
import T17.TreeE31Part004
import T17.TreeE31Part005
import T17.TreeE31Part006
import T17.TreeE31Part007
import T17.TreeE31Part008
import T17.TreeE31Part009
import T17.TreeE31Part010
import T17.TreeE31Part011
import T17.TreeE31Part012
import T17.TreeE31Part013
import T17.TreeE31Part014
import T17.TreeE31Part015
import T17.TreeE31Part016

namespace T17.PilotE31
open T17.Labels T17.Trees
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
set_option Elab.async false

def branch0 := batch1 ++ batch2
theorem pass0 : branch0.all c.good = true :=
  Fast.Guard.merge c batch1 batch2 price1 price2

def branch1 := batch0 ++ branch0
theorem pass1 : branch1.all c.good = true :=
  Fast.Guard.merge c batch0 branch0 price0 pass0

def branch2 := batch4 ++ batch5
theorem pass2 : branch2.all c.good = true :=
  Fast.Guard.merge c batch4 batch5 price4 price5

def branch3 := batch3 ++ branch2
theorem pass3 : branch3.all c.good = true :=
  Fast.Guard.merge c batch3 branch2 price3 pass2

def branch4 := branch1 ++ branch3
theorem pass4 : branch4.all c.good = true :=
  Fast.Guard.merge c branch1 branch3 pass1 pass3

def branch5 := batch7 ++ batch8
theorem pass5 : branch5.all c.good = true :=
  Fast.Guard.merge c batch7 batch8 price7 price8

def branch6 := batch6 ++ branch5
theorem pass6 : branch6.all c.good = true :=
  Fast.Guard.merge c batch6 branch5 price6 pass5

def branch7 := batch10 ++ batch11
theorem pass7 : branch7.all c.good = true :=
  Fast.Guard.merge c batch10 batch11 price10 price11

def branch8 := batch9 ++ branch7
theorem pass8 : branch8.all c.good = true :=
  Fast.Guard.merge c batch9 branch7 price9 pass7

def branch9 := branch6 ++ branch8
theorem pass9 : branch9.all c.good = true :=
  Fast.Guard.merge c branch6 branch8 pass6 pass8

def branch10 := branch4 ++ branch9
theorem pass10 : branch10.all c.good = true :=
  Fast.Guard.merge c branch4 branch9 pass4 pass9

def branch11 := batch13 ++ batch14
theorem pass11 : branch11.all c.good = true :=
  Fast.Guard.merge c batch13 batch14 price13 price14

def branch12 := batch12 ++ branch11
theorem pass12 : branch12.all c.good = true :=
  Fast.Guard.merge c batch12 branch11 price12 pass11

def branch13 := batch16 ++ batch17
theorem pass13 : branch13.all c.good = true :=
  Fast.Guard.merge c batch16 batch17 price16 price17

def branch14 := batch15 ++ branch13
theorem pass14 : branch14.all c.good = true :=
  Fast.Guard.merge c batch15 branch13 price15 pass13

def branch15 := branch12 ++ branch14
theorem pass15 : branch15.all c.good = true :=
  Fast.Guard.merge c branch12 branch14 pass12 pass14

def branch16 := batch19 ++ batch20
theorem pass16 : branch16.all c.good = true :=
  Fast.Guard.merge c batch19 batch20 price19 price20

def branch17 := batch18 ++ branch16
theorem pass17 : branch17.all c.good = true :=
  Fast.Guard.merge c batch18 branch16 price18 pass16

def branch18 := batch22 ++ batch23
theorem pass18 : branch18.all c.good = true :=
  Fast.Guard.merge c batch22 batch23 price22 price23

def branch19 := batch21 ++ branch18
theorem pass19 : branch19.all c.good = true :=
  Fast.Guard.merge c batch21 branch18 price21 pass18

def branch20 := branch17 ++ branch19
theorem pass20 : branch20.all c.good = true :=
  Fast.Guard.merge c branch17 branch19 pass17 pass19

def branch21 := branch15 ++ branch20
theorem pass21 : branch21.all c.good = true :=
  Fast.Guard.merge c branch15 branch20 pass15 pass20

def branch22 := branch10 ++ branch21
theorem pass22 : branch22.all c.good = true :=
  Fast.Guard.merge c branch10 branch21 pass10 pass21

def branch23 := batch25 ++ batch26
theorem pass23 : branch23.all c.good = true :=
  Fast.Guard.merge c batch25 batch26 price25 price26

def branch24 := batch24 ++ branch23
theorem pass24 : branch24.all c.good = true :=
  Fast.Guard.merge c batch24 branch23 price24 pass23

def branch25 := batch28 ++ batch29
theorem pass25 : branch25.all c.good = true :=
  Fast.Guard.merge c batch28 batch29 price28 price29

def branch26 := batch27 ++ branch25
theorem pass26 : branch26.all c.good = true :=
  Fast.Guard.merge c batch27 branch25 price27 pass25

def branch27 := branch24 ++ branch26
theorem pass27 : branch27.all c.good = true :=
  Fast.Guard.merge c branch24 branch26 pass24 pass26

def branch28 := batch31 ++ batch32
theorem pass28 : branch28.all c.good = true :=
  Fast.Guard.merge c batch31 batch32 price31 price32

def branch29 := batch30 ++ branch28
theorem pass29 : branch29.all c.good = true :=
  Fast.Guard.merge c batch30 branch28 price30 pass28

def branch30 := batch34 ++ batch35
theorem pass30 : branch30.all c.good = true :=
  Fast.Guard.merge c batch34 batch35 price34 price35

def branch31 := batch33 ++ branch30
theorem pass31 : branch31.all c.good = true :=
  Fast.Guard.merge c batch33 branch30 price33 pass30

def branch32 := branch29 ++ branch31
theorem pass32 : branch32.all c.good = true :=
  Fast.Guard.merge c branch29 branch31 pass29 pass31

def branch33 := branch27 ++ branch32
theorem pass33 : branch33.all c.good = true :=
  Fast.Guard.merge c branch27 branch32 pass27 pass32

def branch34 := batch37 ++ batch38
theorem pass34 : branch34.all c.good = true :=
  Fast.Guard.merge c batch37 batch38 price37 price38

def branch35 := batch36 ++ branch34
theorem pass35 : branch35.all c.good = true :=
  Fast.Guard.merge c batch36 branch34 price36 pass34

def branch36 := batch40 ++ batch41
theorem pass36 : branch36.all c.good = true :=
  Fast.Guard.merge c batch40 batch41 price40 price41

def branch37 := batch39 ++ branch36
theorem pass37 : branch37.all c.good = true :=
  Fast.Guard.merge c batch39 branch36 price39 pass36

def branch38 := branch35 ++ branch37
theorem pass38 : branch38.all c.good = true :=
  Fast.Guard.merge c branch35 branch37 pass35 pass37

def branch39 := batch43 ++ batch44
theorem pass39 : branch39.all c.good = true :=
  Fast.Guard.merge c batch43 batch44 price43 price44

def branch40 := batch42 ++ branch39
theorem pass40 : branch40.all c.good = true :=
  Fast.Guard.merge c batch42 branch39 price42 pass39

def branch41 := batch45 ++ batch46
theorem pass41 : branch41.all c.good = true :=
  Fast.Guard.merge c batch45 batch46 price45 price46

def branch42 := batch47 ++ batch48
theorem pass42 : branch42.all c.good = true :=
  Fast.Guard.merge c batch47 batch48 price47 price48

def branch43 := branch41 ++ branch42
theorem pass43 : branch43.all c.good = true :=
  Fast.Guard.merge c branch41 branch42 pass41 pass42

def branch44 := branch40 ++ branch43
theorem pass44 : branch44.all c.good = true :=
  Fast.Guard.merge c branch40 branch43 pass40 pass43

def branch45 := branch38 ++ branch44
theorem pass45 : branch45.all c.good = true :=
  Fast.Guard.merge c branch38 branch44 pass38 pass44

def branch46 := branch33 ++ branch45
theorem pass46 : branch46.all c.good = true :=
  Fast.Guard.merge c branch33 branch45 pass33 pass45

def branch47 := branch22 ++ branch46
theorem pass47 : branch47.all c.good = true :=
  Fast.Guard.merge c branch22 branch46 pass22 pass46

def branch48 := batch50 ++ batch51
theorem pass48 : branch48.all c.good = true :=
  Fast.Guard.merge c batch50 batch51 price50 price51

def branch49 := batch49 ++ branch48
theorem pass49 : branch49.all c.good = true :=
  Fast.Guard.merge c batch49 branch48 price49 pass48

def branch50 := batch53 ++ batch54
theorem pass50 : branch50.all c.good = true :=
  Fast.Guard.merge c batch53 batch54 price53 price54

def branch51 := batch52 ++ branch50
theorem pass51 : branch51.all c.good = true :=
  Fast.Guard.merge c batch52 branch50 price52 pass50

def branch52 := branch49 ++ branch51
theorem pass52 : branch52.all c.good = true :=
  Fast.Guard.merge c branch49 branch51 pass49 pass51

def branch53 := batch56 ++ batch57
theorem pass53 : branch53.all c.good = true :=
  Fast.Guard.merge c batch56 batch57 price56 price57

def branch54 := batch55 ++ branch53
theorem pass54 : branch54.all c.good = true :=
  Fast.Guard.merge c batch55 branch53 price55 pass53

def branch55 := batch59 ++ batch60
theorem pass55 : branch55.all c.good = true :=
  Fast.Guard.merge c batch59 batch60 price59 price60

def branch56 := batch58 ++ branch55
theorem pass56 : branch56.all c.good = true :=
  Fast.Guard.merge c batch58 branch55 price58 pass55

def branch57 := branch54 ++ branch56
theorem pass57 : branch57.all c.good = true :=
  Fast.Guard.merge c branch54 branch56 pass54 pass56

def branch58 := branch52 ++ branch57
theorem pass58 : branch58.all c.good = true :=
  Fast.Guard.merge c branch52 branch57 pass52 pass57

def branch59 := batch62 ++ batch63
theorem pass59 : branch59.all c.good = true :=
  Fast.Guard.merge c batch62 batch63 price62 price63

def branch60 := batch61 ++ branch59
theorem pass60 : branch60.all c.good = true :=
  Fast.Guard.merge c batch61 branch59 price61 pass59

def branch61 := batch65 ++ batch66
theorem pass61 : branch61.all c.good = true :=
  Fast.Guard.merge c batch65 batch66 price65 price66

def branch62 := batch64 ++ branch61
theorem pass62 : branch62.all c.good = true :=
  Fast.Guard.merge c batch64 branch61 price64 pass61

def branch63 := branch60 ++ branch62
theorem pass63 : branch63.all c.good = true :=
  Fast.Guard.merge c branch60 branch62 pass60 pass62

def branch64 := batch68 ++ batch69
theorem pass64 : branch64.all c.good = true :=
  Fast.Guard.merge c batch68 batch69 price68 price69

def branch65 := batch67 ++ branch64
theorem pass65 : branch65.all c.good = true :=
  Fast.Guard.merge c batch67 branch64 price67 pass64

def branch66 := batch71 ++ batch72
theorem pass66 : branch66.all c.good = true :=
  Fast.Guard.merge c batch71 batch72 price71 price72

def branch67 := batch70 ++ branch66
theorem pass67 : branch67.all c.good = true :=
  Fast.Guard.merge c batch70 branch66 price70 pass66

def branch68 := branch65 ++ branch67
theorem pass68 : branch68.all c.good = true :=
  Fast.Guard.merge c branch65 branch67 pass65 pass67

def branch69 := branch63 ++ branch68
theorem pass69 : branch69.all c.good = true :=
  Fast.Guard.merge c branch63 branch68 pass63 pass68

def branch70 := branch58 ++ branch69
theorem pass70 : branch70.all c.good = true :=
  Fast.Guard.merge c branch58 branch69 pass58 pass69

def branch71 := batch74 ++ batch75
theorem pass71 : branch71.all c.good = true :=
  Fast.Guard.merge c batch74 batch75 price74 price75

def branch72 := batch73 ++ branch71
theorem pass72 : branch72.all c.good = true :=
  Fast.Guard.merge c batch73 branch71 price73 pass71

def branch73 := batch77 ++ batch78
theorem pass73 : branch73.all c.good = true :=
  Fast.Guard.merge c batch77 batch78 price77 price78

def branch74 := batch76 ++ branch73
theorem pass74 : branch74.all c.good = true :=
  Fast.Guard.merge c batch76 branch73 price76 pass73

def branch75 := branch72 ++ branch74
theorem pass75 : branch75.all c.good = true :=
  Fast.Guard.merge c branch72 branch74 pass72 pass74

def branch76 := batch80 ++ batch81
theorem pass76 : branch76.all c.good = true :=
  Fast.Guard.merge c batch80 batch81 price80 price81

def branch77 := batch79 ++ branch76
theorem pass77 : branch77.all c.good = true :=
  Fast.Guard.merge c batch79 branch76 price79 pass76

def branch78 := batch83 ++ batch84
theorem pass78 : branch78.all c.good = true :=
  Fast.Guard.merge c batch83 batch84 price83 price84

def branch79 := batch82 ++ branch78
theorem pass79 : branch79.all c.good = true :=
  Fast.Guard.merge c batch82 branch78 price82 pass78

def branch80 := branch77 ++ branch79
theorem pass80 : branch80.all c.good = true :=
  Fast.Guard.merge c branch77 branch79 pass77 pass79

def branch81 := branch75 ++ branch80
theorem pass81 : branch81.all c.good = true :=
  Fast.Guard.merge c branch75 branch80 pass75 pass80

def branch82 := batch86 ++ batch87
theorem pass82 : branch82.all c.good = true :=
  Fast.Guard.merge c batch86 batch87 price86 price87

def branch83 := batch85 ++ branch82
theorem pass83 : branch83.all c.good = true :=
  Fast.Guard.merge c batch85 branch82 price85 pass82

def branch84 := batch89 ++ batch90
theorem pass84 : branch84.all c.good = true :=
  Fast.Guard.merge c batch89 batch90 price89 price90

def branch85 := batch88 ++ branch84
theorem pass85 : branch85.all c.good = true :=
  Fast.Guard.merge c batch88 branch84 price88 pass84

def branch86 := branch83 ++ branch85
theorem pass86 : branch86.all c.good = true :=
  Fast.Guard.merge c branch83 branch85 pass83 pass85

def branch87 := batch92 ++ batch93
theorem pass87 : branch87.all c.good = true :=
  Fast.Guard.merge c batch92 batch93 price92 price93

def branch88 := batch91 ++ branch87
theorem pass88 : branch88.all c.good = true :=
  Fast.Guard.merge c batch91 branch87 price91 pass87

def branch89 := batch94 ++ batch95
theorem pass89 : branch89.all c.good = true :=
  Fast.Guard.merge c batch94 batch95 price94 price95

def branch90 := batch96 ++ batch97
theorem pass90 : branch90.all c.good = true :=
  Fast.Guard.merge c batch96 batch97 price96 price97

def branch91 := branch89 ++ branch90
theorem pass91 : branch91.all c.good = true :=
  Fast.Guard.merge c branch89 branch90 pass89 pass90

def branch92 := branch88 ++ branch91
theorem pass92 : branch92.all c.good = true :=
  Fast.Guard.merge c branch88 branch91 pass88 pass91

def branch93 := branch86 ++ branch92
theorem pass93 : branch93.all c.good = true :=
  Fast.Guard.merge c branch86 branch92 pass86 pass92

def branch94 := branch81 ++ branch93
theorem pass94 : branch94.all c.good = true :=
  Fast.Guard.merge c branch81 branch93 pass81 pass93

def branch95 := branch70 ++ branch94
theorem pass95 : branch95.all c.good = true :=
  Fast.Guard.merge c branch70 branch94 pass70 pass94

def branch96 := branch47 ++ branch95
theorem pass96 : branch96.all c.good = true :=
  Fast.Guard.merge c branch47 branch95 pass47 pass95

def stream := branch96
theorem prices : stream.all c.good = true := pass96
theorem boxes : V34Batch.fast stream [V34Batch.initial] = true := by decide +kernel
theorem accepted : c.accepted stream = true := Fast.Guard.pass boxes prices

end T17.PilotE31
