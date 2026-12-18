import T17.TreeE19Part000
import T17.TreeE19Part001
import T17.TreeE19Part002
import T17.TreeE19Part003
import T17.TreeE19Part004
import T17.TreeE19Part005
import T17.TreeE19Part006
import T17.TreeE19Part007
import T17.TreeE19Part008
import T17.TreeE19Part009
import T17.TreeE19Part010
import T17.TreeE19Part011

namespace T17.PilotE19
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

def branch4 := batch6 ++ batch7
theorem pass4 : branch4.all c.good = true :=
  Fast.Guard.merge c batch6 batch7 price6 price7

def branch5 := branch3 ++ branch4
theorem pass5 : branch5.all c.good = true :=
  Fast.Guard.merge c branch3 branch4 pass3 pass4

def branch6 := branch2 ++ branch5
theorem pass6 : branch6.all c.good = true :=
  Fast.Guard.merge c branch2 branch5 pass2 pass5

def branch7 := batch8 ++ batch9
theorem pass7 : branch7.all c.good = true :=
  Fast.Guard.merge c batch8 batch9 price8 price9

def branch8 := batch10 ++ batch11
theorem pass8 : branch8.all c.good = true :=
  Fast.Guard.merge c batch10 batch11 price10 price11

def branch9 := branch7 ++ branch8
theorem pass9 : branch9.all c.good = true :=
  Fast.Guard.merge c branch7 branch8 pass7 pass8

def branch10 := batch12 ++ batch13
theorem pass10 : branch10.all c.good = true :=
  Fast.Guard.merge c batch12 batch13 price12 price13

def branch11 := batch15 ++ batch16
theorem pass11 : branch11.all c.good = true :=
  Fast.Guard.merge c batch15 batch16 price15 price16

def branch12 := batch14 ++ branch11
theorem pass12 : branch12.all c.good = true :=
  Fast.Guard.merge c batch14 branch11 price14 pass11

def branch13 := branch10 ++ branch12
theorem pass13 : branch13.all c.good = true :=
  Fast.Guard.merge c branch10 branch12 pass10 pass12

def branch14 := branch9 ++ branch13
theorem pass14 : branch14.all c.good = true :=
  Fast.Guard.merge c branch9 branch13 pass9 pass13

def branch15 := branch6 ++ branch14
theorem pass15 : branch15.all c.good = true :=
  Fast.Guard.merge c branch6 branch14 pass6 pass14

def branch16 := batch17 ++ batch18
theorem pass16 : branch16.all c.good = true :=
  Fast.Guard.merge c batch17 batch18 price17 price18

def branch17 := batch19 ++ batch20
theorem pass17 : branch17.all c.good = true :=
  Fast.Guard.merge c batch19 batch20 price19 price20

def branch18 := branch16 ++ branch17
theorem pass18 : branch18.all c.good = true :=
  Fast.Guard.merge c branch16 branch17 pass16 pass17

def branch19 := batch21 ++ batch22
theorem pass19 : branch19.all c.good = true :=
  Fast.Guard.merge c batch21 batch22 price21 price22

def branch20 := batch24 ++ batch25
theorem pass20 : branch20.all c.good = true :=
  Fast.Guard.merge c batch24 batch25 price24 price25

def branch21 := batch23 ++ branch20
theorem pass21 : branch21.all c.good = true :=
  Fast.Guard.merge c batch23 branch20 price23 pass20

def branch22 := branch19 ++ branch21
theorem pass22 : branch22.all c.good = true :=
  Fast.Guard.merge c branch19 branch21 pass19 pass21

def branch23 := branch18 ++ branch22
theorem pass23 : branch23.all c.good = true :=
  Fast.Guard.merge c branch18 branch22 pass18 pass22

def branch24 := batch26 ++ batch27
theorem pass24 : branch24.all c.good = true :=
  Fast.Guard.merge c batch26 batch27 price26 price27

def branch25 := batch28 ++ batch29
theorem pass25 : branch25.all c.good = true :=
  Fast.Guard.merge c batch28 batch29 price28 price29

def branch26 := branch24 ++ branch25
theorem pass26 : branch26.all c.good = true :=
  Fast.Guard.merge c branch24 branch25 pass24 pass25

def branch27 := batch30 ++ batch31
theorem pass27 : branch27.all c.good = true :=
  Fast.Guard.merge c batch30 batch31 price30 price31

def branch28 := batch33 ++ batch34
theorem pass28 : branch28.all c.good = true :=
  Fast.Guard.merge c batch33 batch34 price33 price34

def branch29 := batch32 ++ branch28
theorem pass29 : branch29.all c.good = true :=
  Fast.Guard.merge c batch32 branch28 price32 pass28

def branch30 := branch27 ++ branch29
theorem pass30 : branch30.all c.good = true :=
  Fast.Guard.merge c branch27 branch29 pass27 pass29

def branch31 := branch26 ++ branch30
theorem pass31 : branch31.all c.good = true :=
  Fast.Guard.merge c branch26 branch30 pass26 pass30

def branch32 := branch23 ++ branch31
theorem pass32 : branch32.all c.good = true :=
  Fast.Guard.merge c branch23 branch31 pass23 pass31

def branch33 := branch15 ++ branch32
theorem pass33 : branch33.all c.good = true :=
  Fast.Guard.merge c branch15 branch32 pass15 pass32

def branch34 := batch35 ++ batch36
theorem pass34 : branch34.all c.good = true :=
  Fast.Guard.merge c batch35 batch36 price35 price36

def branch35 := batch37 ++ batch38
theorem pass35 : branch35.all c.good = true :=
  Fast.Guard.merge c batch37 batch38 price37 price38

def branch36 := branch34 ++ branch35
theorem pass36 : branch36.all c.good = true :=
  Fast.Guard.merge c branch34 branch35 pass34 pass35

def branch37 := batch39 ++ batch40
theorem pass37 : branch37.all c.good = true :=
  Fast.Guard.merge c batch39 batch40 price39 price40

def branch38 := batch42 ++ batch43
theorem pass38 : branch38.all c.good = true :=
  Fast.Guard.merge c batch42 batch43 price42 price43

def branch39 := batch41 ++ branch38
theorem pass39 : branch39.all c.good = true :=
  Fast.Guard.merge c batch41 branch38 price41 pass38

def branch40 := branch37 ++ branch39
theorem pass40 : branch40.all c.good = true :=
  Fast.Guard.merge c branch37 branch39 pass37 pass39

def branch41 := branch36 ++ branch40
theorem pass41 : branch41.all c.good = true :=
  Fast.Guard.merge c branch36 branch40 pass36 pass40

def branch42 := batch44 ++ batch45
theorem pass42 : branch42.all c.good = true :=
  Fast.Guard.merge c batch44 batch45 price44 price45

def branch43 := batch46 ++ batch47
theorem pass43 : branch43.all c.good = true :=
  Fast.Guard.merge c batch46 batch47 price46 price47

def branch44 := branch42 ++ branch43
theorem pass44 : branch44.all c.good = true :=
  Fast.Guard.merge c branch42 branch43 pass42 pass43

def branch45 := batch48 ++ batch49
theorem pass45 : branch45.all c.good = true :=
  Fast.Guard.merge c batch48 batch49 price48 price49

def branch46 := batch51 ++ batch52
theorem pass46 : branch46.all c.good = true :=
  Fast.Guard.merge c batch51 batch52 price51 price52

def branch47 := batch50 ++ branch46
theorem pass47 : branch47.all c.good = true :=
  Fast.Guard.merge c batch50 branch46 price50 pass46

def branch48 := branch45 ++ branch47
theorem pass48 : branch48.all c.good = true :=
  Fast.Guard.merge c branch45 branch47 pass45 pass47

def branch49 := branch44 ++ branch48
theorem pass49 : branch49.all c.good = true :=
  Fast.Guard.merge c branch44 branch48 pass44 pass48

def branch50 := branch41 ++ branch49
theorem pass50 : branch50.all c.good = true :=
  Fast.Guard.merge c branch41 branch49 pass41 pass49

def branch51 := batch53 ++ batch54
theorem pass51 : branch51.all c.good = true :=
  Fast.Guard.merge c batch53 batch54 price53 price54

def branch52 := batch55 ++ batch56
theorem pass52 : branch52.all c.good = true :=
  Fast.Guard.merge c batch55 batch56 price55 price56

def branch53 := branch51 ++ branch52
theorem pass53 : branch53.all c.good = true :=
  Fast.Guard.merge c branch51 branch52 pass51 pass52

def branch54 := batch57 ++ batch58
theorem pass54 : branch54.all c.good = true :=
  Fast.Guard.merge c batch57 batch58 price57 price58

def branch55 := batch60 ++ batch61
theorem pass55 : branch55.all c.good = true :=
  Fast.Guard.merge c batch60 batch61 price60 price61

def branch56 := batch59 ++ branch55
theorem pass56 : branch56.all c.good = true :=
  Fast.Guard.merge c batch59 branch55 price59 pass55

def branch57 := branch54 ++ branch56
theorem pass57 : branch57.all c.good = true :=
  Fast.Guard.merge c branch54 branch56 pass54 pass56

def branch58 := branch53 ++ branch57
theorem pass58 : branch58.all c.good = true :=
  Fast.Guard.merge c branch53 branch57 pass53 pass57

def branch59 := batch62 ++ batch63
theorem pass59 : branch59.all c.good = true :=
  Fast.Guard.merge c batch62 batch63 price62 price63

def branch60 := batch64 ++ batch65
theorem pass60 : branch60.all c.good = true :=
  Fast.Guard.merge c batch64 batch65 price64 price65

def branch61 := branch59 ++ branch60
theorem pass61 : branch61.all c.good = true :=
  Fast.Guard.merge c branch59 branch60 pass59 pass60

def branch62 := batch66 ++ batch67
theorem pass62 : branch62.all c.good = true :=
  Fast.Guard.merge c batch66 batch67 price66 price67

def branch63 := batch69 ++ batch70
theorem pass63 : branch63.all c.good = true :=
  Fast.Guard.merge c batch69 batch70 price69 price70

def branch64 := batch68 ++ branch63
theorem pass64 : branch64.all c.good = true :=
  Fast.Guard.merge c batch68 branch63 price68 pass63

def branch65 := branch62 ++ branch64
theorem pass65 : branch65.all c.good = true :=
  Fast.Guard.merge c branch62 branch64 pass62 pass64

def branch66 := branch61 ++ branch65
theorem pass66 : branch66.all c.good = true :=
  Fast.Guard.merge c branch61 branch65 pass61 pass65

def branch67 := branch58 ++ branch66
theorem pass67 : branch67.all c.good = true :=
  Fast.Guard.merge c branch58 branch66 pass58 pass66

def branch68 := branch50 ++ branch67
theorem pass68 : branch68.all c.good = true :=
  Fast.Guard.merge c branch50 branch67 pass50 pass67

def branch69 := branch33 ++ branch68
theorem pass69 : branch69.all c.good = true :=
  Fast.Guard.merge c branch33 branch68 pass33 pass68

def stream := branch69
theorem prices : stream.all c.good = true := pass69
theorem boxes : V34Batch.fast stream [V34Batch.initial] = true := by decide +kernel
theorem accepted : c.accepted stream = true := Fast.Guard.pass boxes prices

end T17.PilotE19
