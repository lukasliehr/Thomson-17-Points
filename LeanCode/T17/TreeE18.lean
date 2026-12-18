import T17.TreeE18Rate000
import T17.TreeE18Rate001
import T17.TreeE18Rate002
import T17.TreeE18Rate003
import T17.TreeE18Rate004
import T17.TreeE18Rate005
import T17.TreeE18Rate006
import T17.TreeE18Rate007
import T17.TreeE18Rate008

namespace T17.PilotE18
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

def branch20 := batch23 ++ batch24
theorem pass20 : branch20.all c.good = true :=
  Fast.Guard.merge c batch23 batch24 price23 price24

def branch21 := branch19 ++ branch20
theorem pass21 : branch21.all c.good = true :=
  Fast.Guard.merge c branch19 branch20 pass19 pass20

def branch22 := branch18 ++ branch21
theorem pass22 : branch22.all c.good = true :=
  Fast.Guard.merge c branch18 branch21 pass18 pass21

def branch23 := batch25 ++ batch26
theorem pass23 : branch23.all c.good = true :=
  Fast.Guard.merge c batch25 batch26 price25 price26

def branch24 := batch27 ++ batch28
theorem pass24 : branch24.all c.good = true :=
  Fast.Guard.merge c batch27 batch28 price27 price28

def branch25 := branch23 ++ branch24
theorem pass25 : branch25.all c.good = true :=
  Fast.Guard.merge c branch23 branch24 pass23 pass24

def branch26 := batch29 ++ batch30
theorem pass26 : branch26.all c.good = true :=
  Fast.Guard.merge c batch29 batch30 price29 price30

def branch27 := batch32 ++ batch33
theorem pass27 : branch27.all c.good = true :=
  Fast.Guard.merge c batch32 batch33 price32 price33

def branch28 := batch31 ++ branch27
theorem pass28 : branch28.all c.good = true :=
  Fast.Guard.merge c batch31 branch27 price31 pass27

def branch29 := branch26 ++ branch28
theorem pass29 : branch29.all c.good = true :=
  Fast.Guard.merge c branch26 branch28 pass26 pass28

def branch30 := branch25 ++ branch29
theorem pass30 : branch30.all c.good = true :=
  Fast.Guard.merge c branch25 branch29 pass25 pass29

def branch31 := branch22 ++ branch30
theorem pass31 : branch31.all c.good = true :=
  Fast.Guard.merge c branch22 branch30 pass22 pass30

def branch32 := branch15 ++ branch31
theorem pass32 : branch32.all c.good = true :=
  Fast.Guard.merge c branch15 branch31 pass15 pass31

def branch33 := batch34 ++ batch35
theorem pass33 : branch33.all c.good = true :=
  Fast.Guard.merge c batch34 batch35 price34 price35

def branch34 := batch36 ++ batch37
theorem pass34 : branch34.all c.good = true :=
  Fast.Guard.merge c batch36 batch37 price36 price37

def branch35 := branch33 ++ branch34
theorem pass35 : branch35.all c.good = true :=
  Fast.Guard.merge c branch33 branch34 pass33 pass34

def branch36 := batch38 ++ batch39
theorem pass36 : branch36.all c.good = true :=
  Fast.Guard.merge c batch38 batch39 price38 price39

def branch37 := batch40 ++ batch41
theorem pass37 : branch37.all c.good = true :=
  Fast.Guard.merge c batch40 batch41 price40 price41

def branch38 := branch36 ++ branch37
theorem pass38 : branch38.all c.good = true :=
  Fast.Guard.merge c branch36 branch37 pass36 pass37

def branch39 := branch35 ++ branch38
theorem pass39 : branch39.all c.good = true :=
  Fast.Guard.merge c branch35 branch38 pass35 pass38

def branch40 := batch42 ++ batch43
theorem pass40 : branch40.all c.good = true :=
  Fast.Guard.merge c batch42 batch43 price42 price43

def branch41 := batch44 ++ batch45
theorem pass41 : branch41.all c.good = true :=
  Fast.Guard.merge c batch44 batch45 price44 price45

def branch42 := branch40 ++ branch41
theorem pass42 : branch42.all c.good = true :=
  Fast.Guard.merge c branch40 branch41 pass40 pass41

def branch43 := batch46 ++ batch47
theorem pass43 : branch43.all c.good = true :=
  Fast.Guard.merge c batch46 batch47 price46 price47

def branch44 := batch49 ++ batch50
theorem pass44 : branch44.all c.good = true :=
  Fast.Guard.merge c batch49 batch50 price49 price50

def branch45 := batch48 ++ branch44
theorem pass45 : branch45.all c.good = true :=
  Fast.Guard.merge c batch48 branch44 price48 pass44

def branch46 := branch43 ++ branch45
theorem pass46 : branch46.all c.good = true :=
  Fast.Guard.merge c branch43 branch45 pass43 pass45

def branch47 := branch42 ++ branch46
theorem pass47 : branch47.all c.good = true :=
  Fast.Guard.merge c branch42 branch46 pass42 pass46

def branch48 := branch39 ++ branch47
theorem pass48 : branch48.all c.good = true :=
  Fast.Guard.merge c branch39 branch47 pass39 pass47

def branch49 := batch51 ++ batch52
theorem pass49 : branch49.all c.good = true :=
  Fast.Guard.merge c batch51 batch52 price51 price52

def branch50 := batch53 ++ batch54
theorem pass50 : branch50.all c.good = true :=
  Fast.Guard.merge c batch53 batch54 price53 price54

def branch51 := branch49 ++ branch50
theorem pass51 : branch51.all c.good = true :=
  Fast.Guard.merge c branch49 branch50 pass49 pass50

def branch52 := batch55 ++ batch56
theorem pass52 : branch52.all c.good = true :=
  Fast.Guard.merge c batch55 batch56 price55 price56

def branch53 := batch58 ++ batch59
theorem pass53 : branch53.all c.good = true :=
  Fast.Guard.merge c batch58 batch59 price58 price59

def branch54 := batch57 ++ branch53
theorem pass54 : branch54.all c.good = true :=
  Fast.Guard.merge c batch57 branch53 price57 pass53

def branch55 := branch52 ++ branch54
theorem pass55 : branch55.all c.good = true :=
  Fast.Guard.merge c branch52 branch54 pass52 pass54

def branch56 := branch51 ++ branch55
theorem pass56 : branch56.all c.good = true :=
  Fast.Guard.merge c branch51 branch55 pass51 pass55

def branch57 := batch60 ++ batch61
theorem pass57 : branch57.all c.good = true :=
  Fast.Guard.merge c batch60 batch61 price60 price61

def branch58 := batch62 ++ batch63
theorem pass58 : branch58.all c.good = true :=
  Fast.Guard.merge c batch62 batch63 price62 price63

def branch59 := branch57 ++ branch58
theorem pass59 : branch59.all c.good = true :=
  Fast.Guard.merge c branch57 branch58 pass57 pass58

def branch60 := batch64 ++ batch65
theorem pass60 : branch60.all c.good = true :=
  Fast.Guard.merge c batch64 batch65 price64 price65

def branch61 := batch67 ++ batch68
theorem pass61 : branch61.all c.good = true :=
  Fast.Guard.merge c batch67 batch68 price67 price68

def branch62 := batch66 ++ branch61
theorem pass62 : branch62.all c.good = true :=
  Fast.Guard.merge c batch66 branch61 price66 pass61

def branch63 := branch60 ++ branch62
theorem pass63 : branch63.all c.good = true :=
  Fast.Guard.merge c branch60 branch62 pass60 pass62

def branch64 := branch59 ++ branch63
theorem pass64 : branch64.all c.good = true :=
  Fast.Guard.merge c branch59 branch63 pass59 pass63

def branch65 := branch56 ++ branch64
theorem pass65 : branch65.all c.good = true :=
  Fast.Guard.merge c branch56 branch64 pass56 pass64

def branch66 := branch48 ++ branch65
theorem pass66 : branch66.all c.good = true :=
  Fast.Guard.merge c branch48 branch65 pass48 pass65

def branch67 := branch32 ++ branch66
theorem pass67 : branch67.all c.good = true :=
  Fast.Guard.merge c branch32 branch66 pass32 pass66

def branch68 := batch69 ++ batch70
theorem pass68 : branch68.all c.good = true :=
  Fast.Guard.merge c batch69 batch70 price69 price70

def branch69 := batch71 ++ batch72
theorem pass69 : branch69.all c.good = true :=
  Fast.Guard.merge c batch71 batch72 price71 price72

def branch70 := branch68 ++ branch69
theorem pass70 : branch70.all c.good = true :=
  Fast.Guard.merge c branch68 branch69 pass68 pass69

def branch71 := batch73 ++ batch74
theorem pass71 : branch71.all c.good = true :=
  Fast.Guard.merge c batch73 batch74 price73 price74

def branch72 := batch75 ++ batch76
theorem pass72 : branch72.all c.good = true :=
  Fast.Guard.merge c batch75 batch76 price75 price76

def branch73 := branch71 ++ branch72
theorem pass73 : branch73.all c.good = true :=
  Fast.Guard.merge c branch71 branch72 pass71 pass72

def branch74 := branch70 ++ branch73
theorem pass74 : branch74.all c.good = true :=
  Fast.Guard.merge c branch70 branch73 pass70 pass73

def branch75 := batch77 ++ batch78
theorem pass75 : branch75.all c.good = true :=
  Fast.Guard.merge c batch77 batch78 price77 price78

def branch76 := batch79 ++ batch80
theorem pass76 : branch76.all c.good = true :=
  Fast.Guard.merge c batch79 batch80 price79 price80

def branch77 := branch75 ++ branch76
theorem pass77 : branch77.all c.good = true :=
  Fast.Guard.merge c branch75 branch76 pass75 pass76

def branch78 := batch81 ++ batch82
theorem pass78 : branch78.all c.good = true :=
  Fast.Guard.merge c batch81 batch82 price81 price82

def branch79 := batch84 ++ batch85
theorem pass79 : branch79.all c.good = true :=
  Fast.Guard.merge c batch84 batch85 price84 price85

def branch80 := batch83 ++ branch79
theorem pass80 : branch80.all c.good = true :=
  Fast.Guard.merge c batch83 branch79 price83 pass79

def branch81 := branch78 ++ branch80
theorem pass81 : branch81.all c.good = true :=
  Fast.Guard.merge c branch78 branch80 pass78 pass80

def branch82 := branch77 ++ branch81
theorem pass82 : branch82.all c.good = true :=
  Fast.Guard.merge c branch77 branch81 pass77 pass81

def branch83 := branch74 ++ branch82
theorem pass83 : branch83.all c.good = true :=
  Fast.Guard.merge c branch74 branch82 pass74 pass82

def branch84 := batch86 ++ batch87
theorem pass84 : branch84.all c.good = true :=
  Fast.Guard.merge c batch86 batch87 price86 price87

def branch85 := batch88 ++ batch89
theorem pass85 : branch85.all c.good = true :=
  Fast.Guard.merge c batch88 batch89 price88 price89

def branch86 := branch84 ++ branch85
theorem pass86 : branch86.all c.good = true :=
  Fast.Guard.merge c branch84 branch85 pass84 pass85

def branch87 := batch90 ++ batch91
theorem pass87 : branch87.all c.good = true :=
  Fast.Guard.merge c batch90 batch91 price90 price91

def branch88 := batch92 ++ batch93
theorem pass88 : branch88.all c.good = true :=
  Fast.Guard.merge c batch92 batch93 price92 price93

def branch89 := branch87 ++ branch88
theorem pass89 : branch89.all c.good = true :=
  Fast.Guard.merge c branch87 branch88 pass87 pass88

def branch90 := branch86 ++ branch89
theorem pass90 : branch90.all c.good = true :=
  Fast.Guard.merge c branch86 branch89 pass86 pass89

def branch91 := batch94 ++ batch95
theorem pass91 : branch91.all c.good = true :=
  Fast.Guard.merge c batch94 batch95 price94 price95

def branch92 := batch96 ++ batch97
theorem pass92 : branch92.all c.good = true :=
  Fast.Guard.merge c batch96 batch97 price96 price97

def branch93 := branch91 ++ branch92
theorem pass93 : branch93.all c.good = true :=
  Fast.Guard.merge c branch91 branch92 pass91 pass92

def branch94 := batch98 ++ batch99
theorem pass94 : branch94.all c.good = true :=
  Fast.Guard.merge c batch98 batch99 price98 price99

def branch95 := batch101 ++ batch102
theorem pass95 : branch95.all c.good = true :=
  Fast.Guard.merge c batch101 batch102 price101 price102

def branch96 := batch100 ++ branch95
theorem pass96 : branch96.all c.good = true :=
  Fast.Guard.merge c batch100 branch95 price100 pass95

def branch97 := branch94 ++ branch96
theorem pass97 : branch97.all c.good = true :=
  Fast.Guard.merge c branch94 branch96 pass94 pass96

def branch98 := branch93 ++ branch97
theorem pass98 : branch98.all c.good = true :=
  Fast.Guard.merge c branch93 branch97 pass93 pass97

def branch99 := branch90 ++ branch98
theorem pass99 : branch99.all c.good = true :=
  Fast.Guard.merge c branch90 branch98 pass90 pass98

def branch100 := branch83 ++ branch99
theorem pass100 : branch100.all c.good = true :=
  Fast.Guard.merge c branch83 branch99 pass83 pass99

def branch101 := batch103 ++ batch104
theorem pass101 : branch101.all c.good = true :=
  Fast.Guard.merge c batch103 batch104 price103 price104

def branch102 := batch105 ++ batch106
theorem pass102 : branch102.all c.good = true :=
  Fast.Guard.merge c batch105 batch106 price105 price106

def branch103 := branch101 ++ branch102
theorem pass103 : branch103.all c.good = true :=
  Fast.Guard.merge c branch101 branch102 pass101 pass102

def branch104 := batch107 ++ batch108
theorem pass104 : branch104.all c.good = true :=
  Fast.Guard.merge c batch107 batch108 price107 price108

def branch105 := batch109 ++ batch110
theorem pass105 : branch105.all c.good = true :=
  Fast.Guard.merge c batch109 batch110 price109 price110

def branch106 := branch104 ++ branch105
theorem pass106 : branch106.all c.good = true :=
  Fast.Guard.merge c branch104 branch105 pass104 pass105

def branch107 := branch103 ++ branch106
theorem pass107 : branch107.all c.good = true :=
  Fast.Guard.merge c branch103 branch106 pass103 pass106

def branch108 := batch111 ++ batch112
theorem pass108 : branch108.all c.good = true :=
  Fast.Guard.merge c batch111 batch112 price111 price112

def branch109 := batch113 ++ batch114
theorem pass109 : branch109.all c.good = true :=
  Fast.Guard.merge c batch113 batch114 price113 price114

def branch110 := branch108 ++ branch109
theorem pass110 : branch110.all c.good = true :=
  Fast.Guard.merge c branch108 branch109 pass108 pass109

def branch111 := batch115 ++ batch116
theorem pass111 : branch111.all c.good = true :=
  Fast.Guard.merge c batch115 batch116 price115 price116

def branch112 := batch118 ++ batch119
theorem pass112 : branch112.all c.good = true :=
  Fast.Guard.merge c batch118 batch119 price118 price119

def branch113 := batch117 ++ branch112
theorem pass113 : branch113.all c.good = true :=
  Fast.Guard.merge c batch117 branch112 price117 pass112

def branch114 := branch111 ++ branch113
theorem pass114 : branch114.all c.good = true :=
  Fast.Guard.merge c branch111 branch113 pass111 pass113

def branch115 := branch110 ++ branch114
theorem pass115 : branch115.all c.good = true :=
  Fast.Guard.merge c branch110 branch114 pass110 pass114

def branch116 := branch107 ++ branch115
theorem pass116 : branch116.all c.good = true :=
  Fast.Guard.merge c branch107 branch115 pass107 pass115

def branch117 := batch120 ++ batch121
theorem pass117 : branch117.all c.good = true :=
  Fast.Guard.merge c batch120 batch121 price120 price121

def branch118 := batch122 ++ batch123
theorem pass118 : branch118.all c.good = true :=
  Fast.Guard.merge c batch122 batch123 price122 price123

def branch119 := branch117 ++ branch118
theorem pass119 : branch119.all c.good = true :=
  Fast.Guard.merge c branch117 branch118 pass117 pass118

def branch120 := batch124 ++ batch125
theorem pass120 : branch120.all c.good = true :=
  Fast.Guard.merge c batch124 batch125 price124 price125

def branch121 := batch127 ++ batch128
theorem pass121 : branch121.all c.good = true :=
  Fast.Guard.merge c batch127 batch128 price127 price128

def branch122 := batch126 ++ branch121
theorem pass122 : branch122.all c.good = true :=
  Fast.Guard.merge c batch126 branch121 price126 pass121

def branch123 := branch120 ++ branch122
theorem pass123 : branch123.all c.good = true :=
  Fast.Guard.merge c branch120 branch122 pass120 pass122

def branch124 := branch119 ++ branch123
theorem pass124 : branch124.all c.good = true :=
  Fast.Guard.merge c branch119 branch123 pass119 pass123

def branch125 := batch129 ++ batch130
theorem pass125 : branch125.all c.good = true :=
  Fast.Guard.merge c batch129 batch130 price129 price130

def branch126 := batch131 ++ batch132
theorem pass126 : branch126.all c.good = true :=
  Fast.Guard.merge c batch131 batch132 price131 price132

def branch127 := branch125 ++ branch126
theorem pass127 : branch127.all c.good = true :=
  Fast.Guard.merge c branch125 branch126 pass125 pass126

def branch128 := batch133 ++ batch134
theorem pass128 : branch128.all c.good = true :=
  Fast.Guard.merge c batch133 batch134 price133 price134

def branch129 := batch136 ++ batch137
theorem pass129 : branch129.all c.good = true :=
  Fast.Guard.merge c batch136 batch137 price136 price137

def branch130 := batch135 ++ branch129
theorem pass130 : branch130.all c.good = true :=
  Fast.Guard.merge c batch135 branch129 price135 pass129

def branch131 := branch128 ++ branch130
theorem pass131 : branch131.all c.good = true :=
  Fast.Guard.merge c branch128 branch130 pass128 pass130

def branch132 := branch127 ++ branch131
theorem pass132 : branch132.all c.good = true :=
  Fast.Guard.merge c branch127 branch131 pass127 pass131

def branch133 := branch124 ++ branch132
theorem pass133 : branch133.all c.good = true :=
  Fast.Guard.merge c branch124 branch132 pass124 pass132

def branch134 := branch116 ++ branch133
theorem pass134 : branch134.all c.good = true :=
  Fast.Guard.merge c branch116 branch133 pass116 pass133

def branch135 := branch100 ++ branch134
theorem pass135 : branch135.all c.good = true :=
  Fast.Guard.merge c branch100 branch134 pass100 pass134

def branch136 := branch67 ++ branch135
theorem pass136 : branch136.all c.good = true :=
  Fast.Guard.merge c branch67 branch135 pass67 pass135

def stream := branch136
theorem prices : stream.all c.good = true := pass136
theorem boxes : V34Batch.fast stream [V34Batch.initial] = true := by decide +kernel
theorem accepted : c.accepted stream = true := Fast.Guard.pass boxes prices
end T17.PilotE18
