import T17.TreeE26Part000
import T17.TreeE26Part001
import T17.TreeE26Part002
import T17.TreeE26Part003
import T17.TreeE26Part004
import T17.TreeE26Part005
import T17.TreeE26Part006
import T17.TreeE26Part007
import T17.TreeE26Part008
import T17.TreeE26Part009
import T17.TreeE26Part010
import T17.TreeE26Part011
import T17.TreeE26Part012

namespace T17.PilotE26
open T17.Labels T17.Trees
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
set_option Elab.async false

def branch0 := batch0 ++ batch1
theorem pass0 : branch0.all c.good = true :=
  Fast.Guard.merge c batch0 batch1 price0 price1

def branch1 := batch2 ++ batch3
theorem pass1 : branch1.all c.good = true :=
  Fast.Guard.merge c batch2 batch3 price2 price3

def branch2 := branch0 ++ branch1
theorem pass2 : branch2.all c.good = true :=
  Fast.Guard.merge c branch0 branch1 pass0 pass1

def branch3 := batch4 ++ batch5
theorem pass3 : branch3.all c.good = true :=
  Fast.Guard.merge c batch4 batch5 price4 price5

def branch4 := batch7 ++ batch8
theorem pass4 : branch4.all c.good = true :=
  Fast.Guard.merge c batch7 batch8 price7 price8

def branch5 := batch6 ++ branch4
theorem pass5 : branch5.all c.good = true :=
  Fast.Guard.merge c batch6 branch4 price6 pass4

def branch6 := branch3 ++ branch5
theorem pass6 : branch6.all c.good = true :=
  Fast.Guard.merge c branch3 branch5 pass3 pass5

def branch7 := branch2 ++ branch6
theorem pass7 : branch7.all c.good = true :=
  Fast.Guard.merge c branch2 branch6 pass2 pass6

def branch8 := batch9 ++ batch10
theorem pass8 : branch8.all c.good = true :=
  Fast.Guard.merge c batch9 batch10 price9 price10

def branch9 := batch12 ++ batch13
theorem pass9 : branch9.all c.good = true :=
  Fast.Guard.merge c batch12 batch13 price12 price13

def branch10 := batch11 ++ branch9
theorem pass10 : branch10.all c.good = true :=
  Fast.Guard.merge c batch11 branch9 price11 pass9

def branch11 := branch8 ++ branch10
theorem pass11 : branch11.all c.good = true :=
  Fast.Guard.merge c branch8 branch10 pass8 pass10

def branch12 := batch14 ++ batch15
theorem pass12 : branch12.all c.good = true :=
  Fast.Guard.merge c batch14 batch15 price14 price15

def branch13 := batch17 ++ batch18
theorem pass13 : branch13.all c.good = true :=
  Fast.Guard.merge c batch17 batch18 price17 price18

def branch14 := batch16 ++ branch13
theorem pass14 : branch14.all c.good = true :=
  Fast.Guard.merge c batch16 branch13 price16 pass13

def branch15 := branch12 ++ branch14
theorem pass15 : branch15.all c.good = true :=
  Fast.Guard.merge c branch12 branch14 pass12 pass14

def branch16 := branch11 ++ branch15
theorem pass16 : branch16.all c.good = true :=
  Fast.Guard.merge c branch11 branch15 pass11 pass15

def branch17 := branch7 ++ branch16
theorem pass17 : branch17.all c.good = true :=
  Fast.Guard.merge c branch7 branch16 pass7 pass16

def branch18 := batch19 ++ batch20
theorem pass18 : branch18.all c.good = true :=
  Fast.Guard.merge c batch19 batch20 price19 price20

def branch19 := batch22 ++ batch23
theorem pass19 : branch19.all c.good = true :=
  Fast.Guard.merge c batch22 batch23 price22 price23

def branch20 := batch21 ++ branch19
theorem pass20 : branch20.all c.good = true :=
  Fast.Guard.merge c batch21 branch19 price21 pass19

def branch21 := branch18 ++ branch20
theorem pass21 : branch21.all c.good = true :=
  Fast.Guard.merge c branch18 branch20 pass18 pass20

def branch22 := batch24 ++ batch25
theorem pass22 : branch22.all c.good = true :=
  Fast.Guard.merge c batch24 batch25 price24 price25

def branch23 := batch27 ++ batch28
theorem pass23 : branch23.all c.good = true :=
  Fast.Guard.merge c batch27 batch28 price27 price28

def branch24 := batch26 ++ branch23
theorem pass24 : branch24.all c.good = true :=
  Fast.Guard.merge c batch26 branch23 price26 pass23

def branch25 := branch22 ++ branch24
theorem pass25 : branch25.all c.good = true :=
  Fast.Guard.merge c branch22 branch24 pass22 pass24

def branch26 := branch21 ++ branch25
theorem pass26 : branch26.all c.good = true :=
  Fast.Guard.merge c branch21 branch25 pass21 pass25

def branch27 := batch29 ++ batch30
theorem pass27 : branch27.all c.good = true :=
  Fast.Guard.merge c batch29 batch30 price29 price30

def branch28 := batch32 ++ batch33
theorem pass28 : branch28.all c.good = true :=
  Fast.Guard.merge c batch32 batch33 price32 price33

def branch29 := batch31 ++ branch28
theorem pass29 : branch29.all c.good = true :=
  Fast.Guard.merge c batch31 branch28 price31 pass28

def branch30 := branch27 ++ branch29
theorem pass30 : branch30.all c.good = true :=
  Fast.Guard.merge c branch27 branch29 pass27 pass29

def branch31 := batch34 ++ batch35
theorem pass31 : branch31.all c.good = true :=
  Fast.Guard.merge c batch34 batch35 price34 price35

def branch32 := batch37 ++ batch38
theorem pass32 : branch32.all c.good = true :=
  Fast.Guard.merge c batch37 batch38 price37 price38

def branch33 := batch36 ++ branch32
theorem pass33 : branch33.all c.good = true :=
  Fast.Guard.merge c batch36 branch32 price36 pass32

def branch34 := branch31 ++ branch33
theorem pass34 : branch34.all c.good = true :=
  Fast.Guard.merge c branch31 branch33 pass31 pass33

def branch35 := branch30 ++ branch34
theorem pass35 : branch35.all c.good = true :=
  Fast.Guard.merge c branch30 branch34 pass30 pass34

def branch36 := branch26 ++ branch35
theorem pass36 : branch36.all c.good = true :=
  Fast.Guard.merge c branch26 branch35 pass26 pass35

def branch37 := branch17 ++ branch36
theorem pass37 : branch37.all c.good = true :=
  Fast.Guard.merge c branch17 branch36 pass17 pass36

def branch38 := batch39 ++ batch40
theorem pass38 : branch38.all c.good = true :=
  Fast.Guard.merge c batch39 batch40 price39 price40

def branch39 := batch41 ++ batch42
theorem pass39 : branch39.all c.good = true :=
  Fast.Guard.merge c batch41 batch42 price41 price42

def branch40 := branch38 ++ branch39
theorem pass40 : branch40.all c.good = true :=
  Fast.Guard.merge c branch38 branch39 pass38 pass39

def branch41 := batch43 ++ batch44
theorem pass41 : branch41.all c.good = true :=
  Fast.Guard.merge c batch43 batch44 price43 price44

def branch42 := batch46 ++ batch47
theorem pass42 : branch42.all c.good = true :=
  Fast.Guard.merge c batch46 batch47 price46 price47

def branch43 := batch45 ++ branch42
theorem pass43 : branch43.all c.good = true :=
  Fast.Guard.merge c batch45 branch42 price45 pass42

def branch44 := branch41 ++ branch43
theorem pass44 : branch44.all c.good = true :=
  Fast.Guard.merge c branch41 branch43 pass41 pass43

def branch45 := branch40 ++ branch44
theorem pass45 : branch45.all c.good = true :=
  Fast.Guard.merge c branch40 branch44 pass40 pass44

def branch46 := batch48 ++ batch49
theorem pass46 : branch46.all c.good = true :=
  Fast.Guard.merge c batch48 batch49 price48 price49

def branch47 := batch51 ++ batch52
theorem pass47 : branch47.all c.good = true :=
  Fast.Guard.merge c batch51 batch52 price51 price52

def branch48 := batch50 ++ branch47
theorem pass48 : branch48.all c.good = true :=
  Fast.Guard.merge c batch50 branch47 price50 pass47

def branch49 := branch46 ++ branch48
theorem pass49 : branch49.all c.good = true :=
  Fast.Guard.merge c branch46 branch48 pass46 pass48

def branch50 := batch53 ++ batch54
theorem pass50 : branch50.all c.good = true :=
  Fast.Guard.merge c batch53 batch54 price53 price54

def branch51 := batch56 ++ batch57
theorem pass51 : branch51.all c.good = true :=
  Fast.Guard.merge c batch56 batch57 price56 price57

def branch52 := batch55 ++ branch51
theorem pass52 : branch52.all c.good = true :=
  Fast.Guard.merge c batch55 branch51 price55 pass51

def branch53 := branch50 ++ branch52
theorem pass53 : branch53.all c.good = true :=
  Fast.Guard.merge c branch50 branch52 pass50 pass52

def branch54 := branch49 ++ branch53
theorem pass54 : branch54.all c.good = true :=
  Fast.Guard.merge c branch49 branch53 pass49 pass53

def branch55 := branch45 ++ branch54
theorem pass55 : branch55.all c.good = true :=
  Fast.Guard.merge c branch45 branch54 pass45 pass54

def branch56 := batch58 ++ batch59
theorem pass56 : branch56.all c.good = true :=
  Fast.Guard.merge c batch58 batch59 price58 price59

def branch57 := batch61 ++ batch62
theorem pass57 : branch57.all c.good = true :=
  Fast.Guard.merge c batch61 batch62 price61 price62

def branch58 := batch60 ++ branch57
theorem pass58 : branch58.all c.good = true :=
  Fast.Guard.merge c batch60 branch57 price60 pass57

def branch59 := branch56 ++ branch58
theorem pass59 : branch59.all c.good = true :=
  Fast.Guard.merge c branch56 branch58 pass56 pass58

def branch60 := batch63 ++ batch64
theorem pass60 : branch60.all c.good = true :=
  Fast.Guard.merge c batch63 batch64 price63 price64

def branch61 := batch66 ++ batch67
theorem pass61 : branch61.all c.good = true :=
  Fast.Guard.merge c batch66 batch67 price66 price67

def branch62 := batch65 ++ branch61
theorem pass62 : branch62.all c.good = true :=
  Fast.Guard.merge c batch65 branch61 price65 pass61

def branch63 := branch60 ++ branch62
theorem pass63 : branch63.all c.good = true :=
  Fast.Guard.merge c branch60 branch62 pass60 pass62

def branch64 := branch59 ++ branch63
theorem pass64 : branch64.all c.good = true :=
  Fast.Guard.merge c branch59 branch63 pass59 pass63

def branch65 := batch68 ++ batch69
theorem pass65 : branch65.all c.good = true :=
  Fast.Guard.merge c batch68 batch69 price68 price69

def branch66 := batch71 ++ batch72
theorem pass66 : branch66.all c.good = true :=
  Fast.Guard.merge c batch71 batch72 price71 price72

def branch67 := batch70 ++ branch66
theorem pass67 : branch67.all c.good = true :=
  Fast.Guard.merge c batch70 branch66 price70 pass66

def branch68 := branch65 ++ branch67
theorem pass68 : branch68.all c.good = true :=
  Fast.Guard.merge c branch65 branch67 pass65 pass67

def branch69 := batch73 ++ batch74
theorem pass69 : branch69.all c.good = true :=
  Fast.Guard.merge c batch73 batch74 price73 price74

def branch70 := batch76 ++ batch77
theorem pass70 : branch70.all c.good = true :=
  Fast.Guard.merge c batch76 batch77 price76 price77

def branch71 := batch75 ++ branch70
theorem pass71 : branch71.all c.good = true :=
  Fast.Guard.merge c batch75 branch70 price75 pass70

def branch72 := branch69 ++ branch71
theorem pass72 : branch72.all c.good = true :=
  Fast.Guard.merge c branch69 branch71 pass69 pass71

def branch73 := branch68 ++ branch72
theorem pass73 : branch73.all c.good = true :=
  Fast.Guard.merge c branch68 branch72 pass68 pass72

def branch74 := branch64 ++ branch73
theorem pass74 : branch74.all c.good = true :=
  Fast.Guard.merge c branch64 branch73 pass64 pass73

def branch75 := branch55 ++ branch74
theorem pass75 : branch75.all c.good = true :=
  Fast.Guard.merge c branch55 branch74 pass55 pass74

def branch76 := branch37 ++ branch75
theorem pass76 : branch76.all c.good = true :=
  Fast.Guard.merge c branch37 branch75 pass37 pass75

def stream := branch76
theorem prices : stream.all c.good = true := pass76
theorem boxes : V34Batch.fast stream [V34Batch.initial] = true := by decide +kernel
theorem accepted : c.accepted stream = true := Fast.Guard.pass boxes prices

end T17.PilotE26
