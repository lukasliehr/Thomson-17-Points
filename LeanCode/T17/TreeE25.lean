import T17.TreeE25Rate000
import T17.TreeE25Rate001
import T17.TreeE25Rate002
import T17.TreeE25Rate003
import T17.TreeE25Rate004
import T17.TreeE25Rate005
import T17.TreeE25Rate006
import T17.TreeE25Rate007

namespace T17.PilotE25
open T17.Labels T17.Trees
set_option maxHeartbeats 0
set_option maxRecDepth 24000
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

def branch11 := batch14 ++ batch15
theorem pass11 : branch11.all c.good = true :=
  Fast.Guard.merge c batch14 batch15 price14 price15

def branch12 := branch10 ++ branch11
theorem pass12 : branch12.all c.good = true :=
  Fast.Guard.merge c branch10 branch11 pass10 pass11

def branch13 := branch9 ++ branch12
theorem pass13 : branch13.all c.good = true :=
  Fast.Guard.merge c branch9 branch12 pass9 pass12

def branch14 := branch6 ++ branch13
theorem pass14 : branch14.all c.good = true :=
  Fast.Guard.merge c branch6 branch13 pass6 pass13

def branch15 := batch16 ++ batch17
theorem pass15 : branch15.all c.good = true :=
  Fast.Guard.merge c batch16 batch17 price16 price17

def branch16 := batch18 ++ batch19
theorem pass16 : branch16.all c.good = true :=
  Fast.Guard.merge c batch18 batch19 price18 price19

def branch17 := branch15 ++ branch16
theorem pass17 : branch17.all c.good = true :=
  Fast.Guard.merge c branch15 branch16 pass15 pass16

def branch18 := batch20 ++ batch21
theorem pass18 : branch18.all c.good = true :=
  Fast.Guard.merge c batch20 batch21 price20 price21

def branch19 := batch22 ++ batch23
theorem pass19 : branch19.all c.good = true :=
  Fast.Guard.merge c batch22 batch23 price22 price23

def branch20 := branch18 ++ branch19
theorem pass20 : branch20.all c.good = true :=
  Fast.Guard.merge c branch18 branch19 pass18 pass19

def branch21 := branch17 ++ branch20
theorem pass21 : branch21.all c.good = true :=
  Fast.Guard.merge c branch17 branch20 pass17 pass20

def branch22 := batch24 ++ batch25
theorem pass22 : branch22.all c.good = true :=
  Fast.Guard.merge c batch24 batch25 price24 price25

def branch23 := batch26 ++ batch27
theorem pass23 : branch23.all c.good = true :=
  Fast.Guard.merge c batch26 batch27 price26 price27

def branch24 := branch22 ++ branch23
theorem pass24 : branch24.all c.good = true :=
  Fast.Guard.merge c branch22 branch23 pass22 pass23

def branch25 := batch28 ++ batch29
theorem pass25 : branch25.all c.good = true :=
  Fast.Guard.merge c batch28 batch29 price28 price29

def branch26 := batch30 ++ batch31
theorem pass26 : branch26.all c.good = true :=
  Fast.Guard.merge c batch30 batch31 price30 price31

def branch27 := branch25 ++ branch26
theorem pass27 : branch27.all c.good = true :=
  Fast.Guard.merge c branch25 branch26 pass25 pass26

def branch28 := branch24 ++ branch27
theorem pass28 : branch28.all c.good = true :=
  Fast.Guard.merge c branch24 branch27 pass24 pass27

def branch29 := branch21 ++ branch28
theorem pass29 : branch29.all c.good = true :=
  Fast.Guard.merge c branch21 branch28 pass21 pass28

def branch30 := branch14 ++ branch29
theorem pass30 : branch30.all c.good = true :=
  Fast.Guard.merge c branch14 branch29 pass14 pass29

def branch31 := batch32 ++ batch33
theorem pass31 : branch31.all c.good = true :=
  Fast.Guard.merge c batch32 batch33 price32 price33

def branch32 := batch34 ++ batch35
theorem pass32 : branch32.all c.good = true :=
  Fast.Guard.merge c batch34 batch35 price34 price35

def branch33 := branch31 ++ branch32
theorem pass33 : branch33.all c.good = true :=
  Fast.Guard.merge c branch31 branch32 pass31 pass32

def branch34 := batch36 ++ batch37
theorem pass34 : branch34.all c.good = true :=
  Fast.Guard.merge c batch36 batch37 price36 price37

def branch35 := batch38 ++ batch39
theorem pass35 : branch35.all c.good = true :=
  Fast.Guard.merge c batch38 batch39 price38 price39

def branch36 := branch34 ++ branch35
theorem pass36 : branch36.all c.good = true :=
  Fast.Guard.merge c branch34 branch35 pass34 pass35

def branch37 := branch33 ++ branch36
theorem pass37 : branch37.all c.good = true :=
  Fast.Guard.merge c branch33 branch36 pass33 pass36

def branch38 := batch40 ++ batch41
theorem pass38 : branch38.all c.good = true :=
  Fast.Guard.merge c batch40 batch41 price40 price41

def branch39 := batch42 ++ batch43
theorem pass39 : branch39.all c.good = true :=
  Fast.Guard.merge c batch42 batch43 price42 price43

def branch40 := branch38 ++ branch39
theorem pass40 : branch40.all c.good = true :=
  Fast.Guard.merge c branch38 branch39 pass38 pass39

def branch41 := batch44 ++ batch45
theorem pass41 : branch41.all c.good = true :=
  Fast.Guard.merge c batch44 batch45 price44 price45

def branch42 := batch46 ++ batch47
theorem pass42 : branch42.all c.good = true :=
  Fast.Guard.merge c batch46 batch47 price46 price47

def branch43 := branch41 ++ branch42
theorem pass43 : branch43.all c.good = true :=
  Fast.Guard.merge c branch41 branch42 pass41 pass42

def branch44 := branch40 ++ branch43
theorem pass44 : branch44.all c.good = true :=
  Fast.Guard.merge c branch40 branch43 pass40 pass43

def branch45 := branch37 ++ branch44
theorem pass45 : branch45.all c.good = true :=
  Fast.Guard.merge c branch37 branch44 pass37 pass44

def branch46 := batch48 ++ batch49
theorem pass46 : branch46.all c.good = true :=
  Fast.Guard.merge c batch48 batch49 price48 price49

def branch47 := batch50 ++ batch51
theorem pass47 : branch47.all c.good = true :=
  Fast.Guard.merge c batch50 batch51 price50 price51

def branch48 := branch46 ++ branch47
theorem pass48 : branch48.all c.good = true :=
  Fast.Guard.merge c branch46 branch47 pass46 pass47

def branch49 := batch52 ++ batch53
theorem pass49 : branch49.all c.good = true :=
  Fast.Guard.merge c batch52 batch53 price52 price53

def branch50 := batch54 ++ batch55
theorem pass50 : branch50.all c.good = true :=
  Fast.Guard.merge c batch54 batch55 price54 price55

def branch51 := branch49 ++ branch50
theorem pass51 : branch51.all c.good = true :=
  Fast.Guard.merge c branch49 branch50 pass49 pass50

def branch52 := branch48 ++ branch51
theorem pass52 : branch52.all c.good = true :=
  Fast.Guard.merge c branch48 branch51 pass48 pass51

def branch53 := batch56 ++ batch57
theorem pass53 : branch53.all c.good = true :=
  Fast.Guard.merge c batch56 batch57 price56 price57

def branch54 := batch58 ++ batch59
theorem pass54 : branch54.all c.good = true :=
  Fast.Guard.merge c batch58 batch59 price58 price59

def branch55 := branch53 ++ branch54
theorem pass55 : branch55.all c.good = true :=
  Fast.Guard.merge c branch53 branch54 pass53 pass54

def branch56 := batch60 ++ batch61
theorem pass56 : branch56.all c.good = true :=
  Fast.Guard.merge c batch60 batch61 price60 price61

def branch57 := batch62 ++ batch63
theorem pass57 : branch57.all c.good = true :=
  Fast.Guard.merge c batch62 batch63 price62 price63

def branch58 := branch56 ++ branch57
theorem pass58 : branch58.all c.good = true :=
  Fast.Guard.merge c branch56 branch57 pass56 pass57

def branch59 := branch55 ++ branch58
theorem pass59 : branch59.all c.good = true :=
  Fast.Guard.merge c branch55 branch58 pass55 pass58

def branch60 := branch52 ++ branch59
theorem pass60 : branch60.all c.good = true :=
  Fast.Guard.merge c branch52 branch59 pass52 pass59

def branch61 := branch45 ++ branch60
theorem pass61 : branch61.all c.good = true :=
  Fast.Guard.merge c branch45 branch60 pass45 pass60

def branch62 := branch30 ++ branch61
theorem pass62 : branch62.all c.good = true :=
  Fast.Guard.merge c branch30 branch61 pass30 pass61

def branch63 := batch64 ++ batch65
theorem pass63 : branch63.all c.good = true :=
  Fast.Guard.merge c batch64 batch65 price64 price65

def branch64 := batch66 ++ batch67
theorem pass64 : branch64.all c.good = true :=
  Fast.Guard.merge c batch66 batch67 price66 price67

def branch65 := branch63 ++ branch64
theorem pass65 : branch65.all c.good = true :=
  Fast.Guard.merge c branch63 branch64 pass63 pass64

def branch66 := batch68 ++ batch69
theorem pass66 : branch66.all c.good = true :=
  Fast.Guard.merge c batch68 batch69 price68 price69

def branch67 := batch70 ++ batch71
theorem pass67 : branch67.all c.good = true :=
  Fast.Guard.merge c batch70 batch71 price70 price71

def branch68 := branch66 ++ branch67
theorem pass68 : branch68.all c.good = true :=
  Fast.Guard.merge c branch66 branch67 pass66 pass67

def branch69 := branch65 ++ branch68
theorem pass69 : branch69.all c.good = true :=
  Fast.Guard.merge c branch65 branch68 pass65 pass68

def branch70 := batch72 ++ batch73
theorem pass70 : branch70.all c.good = true :=
  Fast.Guard.merge c batch72 batch73 price72 price73

def branch71 := batch74 ++ batch75
theorem pass71 : branch71.all c.good = true :=
  Fast.Guard.merge c batch74 batch75 price74 price75

def branch72 := branch70 ++ branch71
theorem pass72 : branch72.all c.good = true :=
  Fast.Guard.merge c branch70 branch71 pass70 pass71

def branch73 := batch76 ++ batch77
theorem pass73 : branch73.all c.good = true :=
  Fast.Guard.merge c batch76 batch77 price76 price77

def branch74 := batch78 ++ batch79
theorem pass74 : branch74.all c.good = true :=
  Fast.Guard.merge c batch78 batch79 price78 price79

def branch75 := branch73 ++ branch74
theorem pass75 : branch75.all c.good = true :=
  Fast.Guard.merge c branch73 branch74 pass73 pass74

def branch76 := branch72 ++ branch75
theorem pass76 : branch76.all c.good = true :=
  Fast.Guard.merge c branch72 branch75 pass72 pass75

def branch77 := branch69 ++ branch76
theorem pass77 : branch77.all c.good = true :=
  Fast.Guard.merge c branch69 branch76 pass69 pass76

def branch78 := batch80 ++ batch81
theorem pass78 : branch78.all c.good = true :=
  Fast.Guard.merge c batch80 batch81 price80 price81

def branch79 := batch82 ++ batch83
theorem pass79 : branch79.all c.good = true :=
  Fast.Guard.merge c batch82 batch83 price82 price83

def branch80 := branch78 ++ branch79
theorem pass80 : branch80.all c.good = true :=
  Fast.Guard.merge c branch78 branch79 pass78 pass79

def branch81 := batch84 ++ batch85
theorem pass81 : branch81.all c.good = true :=
  Fast.Guard.merge c batch84 batch85 price84 price85

def branch82 := batch86 ++ batch87
theorem pass82 : branch82.all c.good = true :=
  Fast.Guard.merge c batch86 batch87 price86 price87

def branch83 := branch81 ++ branch82
theorem pass83 : branch83.all c.good = true :=
  Fast.Guard.merge c branch81 branch82 pass81 pass82

def branch84 := branch80 ++ branch83
theorem pass84 : branch84.all c.good = true :=
  Fast.Guard.merge c branch80 branch83 pass80 pass83

def branch85 := batch88 ++ batch89
theorem pass85 : branch85.all c.good = true :=
  Fast.Guard.merge c batch88 batch89 price88 price89

def branch86 := batch90 ++ batch91
theorem pass86 : branch86.all c.good = true :=
  Fast.Guard.merge c batch90 batch91 price90 price91

def branch87 := branch85 ++ branch86
theorem pass87 : branch87.all c.good = true :=
  Fast.Guard.merge c branch85 branch86 pass85 pass86

def branch88 := batch92 ++ batch93
theorem pass88 : branch88.all c.good = true :=
  Fast.Guard.merge c batch92 batch93 price92 price93

def branch89 := batch94 ++ batch95
theorem pass89 : branch89.all c.good = true :=
  Fast.Guard.merge c batch94 batch95 price94 price95

def branch90 := branch88 ++ branch89
theorem pass90 : branch90.all c.good = true :=
  Fast.Guard.merge c branch88 branch89 pass88 pass89

def branch91 := branch87 ++ branch90
theorem pass91 : branch91.all c.good = true :=
  Fast.Guard.merge c branch87 branch90 pass87 pass90

def branch92 := branch84 ++ branch91
theorem pass92 : branch92.all c.good = true :=
  Fast.Guard.merge c branch84 branch91 pass84 pass91

def branch93 := branch77 ++ branch92
theorem pass93 : branch93.all c.good = true :=
  Fast.Guard.merge c branch77 branch92 pass77 pass92

def branch94 := batch96 ++ batch97
theorem pass94 : branch94.all c.good = true :=
  Fast.Guard.merge c batch96 batch97 price96 price97

def branch95 := batch98 ++ batch99
theorem pass95 : branch95.all c.good = true :=
  Fast.Guard.merge c batch98 batch99 price98 price99

def branch96 := branch94 ++ branch95
theorem pass96 : branch96.all c.good = true :=
  Fast.Guard.merge c branch94 branch95 pass94 pass95

def branch97 := batch100 ++ batch101
theorem pass97 : branch97.all c.good = true :=
  Fast.Guard.merge c batch100 batch101 price100 price101

def branch98 := batch102 ++ batch103
theorem pass98 : branch98.all c.good = true :=
  Fast.Guard.merge c batch102 batch103 price102 price103

def branch99 := branch97 ++ branch98
theorem pass99 : branch99.all c.good = true :=
  Fast.Guard.merge c branch97 branch98 pass97 pass98

def branch100 := branch96 ++ branch99
theorem pass100 : branch100.all c.good = true :=
  Fast.Guard.merge c branch96 branch99 pass96 pass99

def branch101 := batch104 ++ batch105
theorem pass101 : branch101.all c.good = true :=
  Fast.Guard.merge c batch104 batch105 price104 price105

def branch102 := batch106 ++ batch107
theorem pass102 : branch102.all c.good = true :=
  Fast.Guard.merge c batch106 batch107 price106 price107

def branch103 := branch101 ++ branch102
theorem pass103 : branch103.all c.good = true :=
  Fast.Guard.merge c branch101 branch102 pass101 pass102

def branch104 := batch108 ++ batch109
theorem pass104 : branch104.all c.good = true :=
  Fast.Guard.merge c batch108 batch109 price108 price109

def branch105 := batch110 ++ batch111
theorem pass105 : branch105.all c.good = true :=
  Fast.Guard.merge c batch110 batch111 price110 price111

def branch106 := branch104 ++ branch105
theorem pass106 : branch106.all c.good = true :=
  Fast.Guard.merge c branch104 branch105 pass104 pass105

def branch107 := branch103 ++ branch106
theorem pass107 : branch107.all c.good = true :=
  Fast.Guard.merge c branch103 branch106 pass103 pass106

def branch108 := branch100 ++ branch107
theorem pass108 : branch108.all c.good = true :=
  Fast.Guard.merge c branch100 branch107 pass100 pass107

def branch109 := batch112 ++ batch113
theorem pass109 : branch109.all c.good = true :=
  Fast.Guard.merge c batch112 batch113 price112 price113

def branch110 := batch114 ++ batch115
theorem pass110 : branch110.all c.good = true :=
  Fast.Guard.merge c batch114 batch115 price114 price115

def branch111 := branch109 ++ branch110
theorem pass111 : branch111.all c.good = true :=
  Fast.Guard.merge c branch109 branch110 pass109 pass110

def branch112 := batch116 ++ batch117
theorem pass112 : branch112.all c.good = true :=
  Fast.Guard.merge c batch116 batch117 price116 price117

def branch113 := batch118 ++ batch119
theorem pass113 : branch113.all c.good = true :=
  Fast.Guard.merge c batch118 batch119 price118 price119

def branch114 := branch112 ++ branch113
theorem pass114 : branch114.all c.good = true :=
  Fast.Guard.merge c branch112 branch113 pass112 pass113

def branch115 := branch111 ++ branch114
theorem pass115 : branch115.all c.good = true :=
  Fast.Guard.merge c branch111 branch114 pass111 pass114

def branch116 := batch120 ++ batch121
theorem pass116 : branch116.all c.good = true :=
  Fast.Guard.merge c batch120 batch121 price120 price121

def branch117 := batch122 ++ batch123
theorem pass117 : branch117.all c.good = true :=
  Fast.Guard.merge c batch122 batch123 price122 price123

def branch118 := branch116 ++ branch117
theorem pass118 : branch118.all c.good = true :=
  Fast.Guard.merge c branch116 branch117 pass116 pass117

def branch119 := batch124 ++ batch125
theorem pass119 : branch119.all c.good = true :=
  Fast.Guard.merge c batch124 batch125 price124 price125

def branch120 := batch126 ++ batch127
theorem pass120 : branch120.all c.good = true :=
  Fast.Guard.merge c batch126 batch127 price126 price127

def branch121 := branch119 ++ branch120
theorem pass121 : branch121.all c.good = true :=
  Fast.Guard.merge c branch119 branch120 pass119 pass120

def branch122 := branch118 ++ branch121
theorem pass122 : branch122.all c.good = true :=
  Fast.Guard.merge c branch118 branch121 pass118 pass121

def branch123 := branch115 ++ branch122
theorem pass123 : branch123.all c.good = true :=
  Fast.Guard.merge c branch115 branch122 pass115 pass122

def branch124 := branch108 ++ branch123
theorem pass124 : branch124.all c.good = true :=
  Fast.Guard.merge c branch108 branch123 pass108 pass123

def branch125 := branch93 ++ branch124
theorem pass125 : branch125.all c.good = true :=
  Fast.Guard.merge c branch93 branch124 pass93 pass124

def branch126 := branch62 ++ branch125
theorem pass126 : branch126.all c.good = true :=
  Fast.Guard.merge c branch62 branch125 pass62 pass125

def stream := branch126
theorem prices : stream.all c.good = true := pass126
theorem boxes : V34Batch.fast stream [V34Batch.initial] = true := by decide +kernel
theorem accepted : c.accepted stream = true := Fast.Guard.pass boxes prices
end T17.PilotE25
