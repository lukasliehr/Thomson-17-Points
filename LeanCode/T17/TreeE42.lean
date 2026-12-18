import T17.TreeE42Rate000
import T17.TreeE42Rate001
import T17.TreeE42Rate002
import T17.TreeE42Rate003
import T17.TreeE42Rate004
import T17.TreeE42Rate005
import T17.TreeE42Rate006
import T17.TreeE42Rate007
import T17.TreeE42Rate008
import T17.TreeE42Rate009
import T17.TreeE42Rate010
import T17.TreeE42Rate011
import T17.TreeE42Rate012
import T17.TreeE42Rate013
import T17.TreeE42Rate014
import T17.TreeE42Rate015
import T17.TreeE42Rate016
import T17.TreeE42Rate017
import T17.TreeE42Rate018
import T17.TreeE42Rate019
import T17.TreeE42Rate020

namespace T17.PilotE42
open T17.Labels T17.Trees
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def branch0 := batch0 ++ batch1
theorem pass0 : branch0.all c.good = true :=
  Fast.Guard.merge c batch0 batch1 price0 price1

def branch1 := batch3 ++ batch4
theorem pass1 : branch1.all c.good = true :=
  Fast.Guard.merge c batch3 batch4 price3 price4

def branch2 := batch2 ++ branch1
theorem pass2 : branch2.all c.good = true :=
  Fast.Guard.merge c batch2 branch1 price2 pass1

def branch3 := branch0 ++ branch2
theorem pass3 : branch3.all c.good = true :=
  Fast.Guard.merge c branch0 branch2 pass0 pass2

def branch4 := batch5 ++ batch6
theorem pass4 : branch4.all c.good = true :=
  Fast.Guard.merge c batch5 batch6 price5 price6

def branch5 := batch8 ++ batch9
theorem pass5 : branch5.all c.good = true :=
  Fast.Guard.merge c batch8 batch9 price8 price9

def branch6 := batch7 ++ branch5
theorem pass6 : branch6.all c.good = true :=
  Fast.Guard.merge c batch7 branch5 price7 pass5

def branch7 := branch4 ++ branch6
theorem pass7 : branch7.all c.good = true :=
  Fast.Guard.merge c branch4 branch6 pass4 pass6

def branch8 := branch3 ++ branch7
theorem pass8 : branch8.all c.good = true :=
  Fast.Guard.merge c branch3 branch7 pass3 pass7

def branch9 := batch10 ++ batch11
theorem pass9 : branch9.all c.good = true :=
  Fast.Guard.merge c batch10 batch11 price10 price11

def branch10 := batch13 ++ batch14
theorem pass10 : branch10.all c.good = true :=
  Fast.Guard.merge c batch13 batch14 price13 price14

def branch11 := batch12 ++ branch10
theorem pass11 : branch11.all c.good = true :=
  Fast.Guard.merge c batch12 branch10 price12 pass10

def branch12 := branch9 ++ branch11
theorem pass12 : branch12.all c.good = true :=
  Fast.Guard.merge c branch9 branch11 pass9 pass11

def branch13 := batch15 ++ batch16
theorem pass13 : branch13.all c.good = true :=
  Fast.Guard.merge c batch15 batch16 price15 price16

def branch14 := batch18 ++ batch19
theorem pass14 : branch14.all c.good = true :=
  Fast.Guard.merge c batch18 batch19 price18 price19

def branch15 := batch17 ++ branch14
theorem pass15 : branch15.all c.good = true :=
  Fast.Guard.merge c batch17 branch14 price17 pass14

def branch16 := branch13 ++ branch15
theorem pass16 : branch16.all c.good = true :=
  Fast.Guard.merge c branch13 branch15 pass13 pass15

def branch17 := branch12 ++ branch16
theorem pass17 : branch17.all c.good = true :=
  Fast.Guard.merge c branch12 branch16 pass12 pass16

def branch18 := branch8 ++ branch17
theorem pass18 : branch18.all c.good = true :=
  Fast.Guard.merge c branch8 branch17 pass8 pass17

def branch19 := batch20 ++ batch21
theorem pass19 : branch19.all c.good = true :=
  Fast.Guard.merge c batch20 batch21 price20 price21

def branch20 := batch23 ++ batch24
theorem pass20 : branch20.all c.good = true :=
  Fast.Guard.merge c batch23 batch24 price23 price24

def branch21 := batch22 ++ branch20
theorem pass21 : branch21.all c.good = true :=
  Fast.Guard.merge c batch22 branch20 price22 pass20

def branch22 := branch19 ++ branch21
theorem pass22 : branch22.all c.good = true :=
  Fast.Guard.merge c branch19 branch21 pass19 pass21

def branch23 := batch25 ++ batch26
theorem pass23 : branch23.all c.good = true :=
  Fast.Guard.merge c batch25 batch26 price25 price26

def branch24 := batch28 ++ batch29
theorem pass24 : branch24.all c.good = true :=
  Fast.Guard.merge c batch28 batch29 price28 price29

def branch25 := batch27 ++ branch24
theorem pass25 : branch25.all c.good = true :=
  Fast.Guard.merge c batch27 branch24 price27 pass24

def branch26 := branch23 ++ branch25
theorem pass26 : branch26.all c.good = true :=
  Fast.Guard.merge c branch23 branch25 pass23 pass25

def branch27 := branch22 ++ branch26
theorem pass27 : branch27.all c.good = true :=
  Fast.Guard.merge c branch22 branch26 pass22 pass26

def branch28 := batch30 ++ batch31
theorem pass28 : branch28.all c.good = true :=
  Fast.Guard.merge c batch30 batch31 price30 price31

def branch29 := batch33 ++ batch34
theorem pass29 : branch29.all c.good = true :=
  Fast.Guard.merge c batch33 batch34 price33 price34

def branch30 := batch32 ++ branch29
theorem pass30 : branch30.all c.good = true :=
  Fast.Guard.merge c batch32 branch29 price32 pass29

def branch31 := branch28 ++ branch30
theorem pass31 : branch31.all c.good = true :=
  Fast.Guard.merge c branch28 branch30 pass28 pass30

def branch32 := batch36 ++ batch37
theorem pass32 : branch32.all c.good = true :=
  Fast.Guard.merge c batch36 batch37 price36 price37

def branch33 := batch35 ++ branch32
theorem pass33 : branch33.all c.good = true :=
  Fast.Guard.merge c batch35 branch32 price35 pass32

def branch34 := batch39 ++ batch40
theorem pass34 : branch34.all c.good = true :=
  Fast.Guard.merge c batch39 batch40 price39 price40

def branch35 := batch38 ++ branch34
theorem pass35 : branch35.all c.good = true :=
  Fast.Guard.merge c batch38 branch34 price38 pass34

def branch36 := branch33 ++ branch35
theorem pass36 : branch36.all c.good = true :=
  Fast.Guard.merge c branch33 branch35 pass33 pass35

def branch37 := branch31 ++ branch36
theorem pass37 : branch37.all c.good = true :=
  Fast.Guard.merge c branch31 branch36 pass31 pass36

def branch38 := branch27 ++ branch37
theorem pass38 : branch38.all c.good = true :=
  Fast.Guard.merge c branch27 branch37 pass27 pass37

def branch39 := branch18 ++ branch38
theorem pass39 : branch39.all c.good = true :=
  Fast.Guard.merge c branch18 branch38 pass18 pass38

def branch40 := batch41 ++ batch42
theorem pass40 : branch40.all c.good = true :=
  Fast.Guard.merge c batch41 batch42 price41 price42

def branch41 := batch44 ++ batch45
theorem pass41 : branch41.all c.good = true :=
  Fast.Guard.merge c batch44 batch45 price44 price45

def branch42 := batch43 ++ branch41
theorem pass42 : branch42.all c.good = true :=
  Fast.Guard.merge c batch43 branch41 price43 pass41

def branch43 := branch40 ++ branch42
theorem pass43 : branch43.all c.good = true :=
  Fast.Guard.merge c branch40 branch42 pass40 pass42

def branch44 := batch46 ++ batch47
theorem pass44 : branch44.all c.good = true :=
  Fast.Guard.merge c batch46 batch47 price46 price47

def branch45 := batch49 ++ batch50
theorem pass45 : branch45.all c.good = true :=
  Fast.Guard.merge c batch49 batch50 price49 price50

def branch46 := batch48 ++ branch45
theorem pass46 : branch46.all c.good = true :=
  Fast.Guard.merge c batch48 branch45 price48 pass45

def branch47 := branch44 ++ branch46
theorem pass47 : branch47.all c.good = true :=
  Fast.Guard.merge c branch44 branch46 pass44 pass46

def branch48 := branch43 ++ branch47
theorem pass48 : branch48.all c.good = true :=
  Fast.Guard.merge c branch43 branch47 pass43 pass47

def branch49 := batch51 ++ batch52
theorem pass49 : branch49.all c.good = true :=
  Fast.Guard.merge c batch51 batch52 price51 price52

def branch50 := batch54 ++ batch55
theorem pass50 : branch50.all c.good = true :=
  Fast.Guard.merge c batch54 batch55 price54 price55

def branch51 := batch53 ++ branch50
theorem pass51 : branch51.all c.good = true :=
  Fast.Guard.merge c batch53 branch50 price53 pass50

def branch52 := branch49 ++ branch51
theorem pass52 : branch52.all c.good = true :=
  Fast.Guard.merge c branch49 branch51 pass49 pass51

def branch53 := batch56 ++ batch57
theorem pass53 : branch53.all c.good = true :=
  Fast.Guard.merge c batch56 batch57 price56 price57

def branch54 := batch59 ++ batch60
theorem pass54 : branch54.all c.good = true :=
  Fast.Guard.merge c batch59 batch60 price59 price60

def branch55 := batch58 ++ branch54
theorem pass55 : branch55.all c.good = true :=
  Fast.Guard.merge c batch58 branch54 price58 pass54

def branch56 := branch53 ++ branch55
theorem pass56 : branch56.all c.good = true :=
  Fast.Guard.merge c branch53 branch55 pass53 pass55

def branch57 := branch52 ++ branch56
theorem pass57 : branch57.all c.good = true :=
  Fast.Guard.merge c branch52 branch56 pass52 pass56

def branch58 := branch48 ++ branch57
theorem pass58 : branch58.all c.good = true :=
  Fast.Guard.merge c branch48 branch57 pass48 pass57

def branch59 := batch61 ++ batch62
theorem pass59 : branch59.all c.good = true :=
  Fast.Guard.merge c batch61 batch62 price61 price62

def branch60 := batch64 ++ batch65
theorem pass60 : branch60.all c.good = true :=
  Fast.Guard.merge c batch64 batch65 price64 price65

def branch61 := batch63 ++ branch60
theorem pass61 : branch61.all c.good = true :=
  Fast.Guard.merge c batch63 branch60 price63 pass60

def branch62 := branch59 ++ branch61
theorem pass62 : branch62.all c.good = true :=
  Fast.Guard.merge c branch59 branch61 pass59 pass61

def branch63 := batch66 ++ batch67
theorem pass63 : branch63.all c.good = true :=
  Fast.Guard.merge c batch66 batch67 price66 price67

def branch64 := batch69 ++ batch70
theorem pass64 : branch64.all c.good = true :=
  Fast.Guard.merge c batch69 batch70 price69 price70

def branch65 := batch68 ++ branch64
theorem pass65 : branch65.all c.good = true :=
  Fast.Guard.merge c batch68 branch64 price68 pass64

def branch66 := branch63 ++ branch65
theorem pass66 : branch66.all c.good = true :=
  Fast.Guard.merge c branch63 branch65 pass63 pass65

def branch67 := branch62 ++ branch66
theorem pass67 : branch67.all c.good = true :=
  Fast.Guard.merge c branch62 branch66 pass62 pass66

def branch68 := batch71 ++ batch72
theorem pass68 : branch68.all c.good = true :=
  Fast.Guard.merge c batch71 batch72 price71 price72

def branch69 := batch74 ++ batch75
theorem pass69 : branch69.all c.good = true :=
  Fast.Guard.merge c batch74 batch75 price74 price75

def branch70 := batch73 ++ branch69
theorem pass70 : branch70.all c.good = true :=
  Fast.Guard.merge c batch73 branch69 price73 pass69

def branch71 := branch68 ++ branch70
theorem pass71 : branch71.all c.good = true :=
  Fast.Guard.merge c branch68 branch70 pass68 pass70

def branch72 := batch77 ++ batch78
theorem pass72 : branch72.all c.good = true :=
  Fast.Guard.merge c batch77 batch78 price77 price78

def branch73 := batch76 ++ branch72
theorem pass73 : branch73.all c.good = true :=
  Fast.Guard.merge c batch76 branch72 price76 pass72

def branch74 := batch80 ++ batch81
theorem pass74 : branch74.all c.good = true :=
  Fast.Guard.merge c batch80 batch81 price80 price81

def branch75 := batch79 ++ branch74
theorem pass75 : branch75.all c.good = true :=
  Fast.Guard.merge c batch79 branch74 price79 pass74

def branch76 := branch73 ++ branch75
theorem pass76 : branch76.all c.good = true :=
  Fast.Guard.merge c branch73 branch75 pass73 pass75

def branch77 := branch71 ++ branch76
theorem pass77 : branch77.all c.good = true :=
  Fast.Guard.merge c branch71 branch76 pass71 pass76

def branch78 := branch67 ++ branch77
theorem pass78 : branch78.all c.good = true :=
  Fast.Guard.merge c branch67 branch77 pass67 pass77

def branch79 := branch58 ++ branch78
theorem pass79 : branch79.all c.good = true :=
  Fast.Guard.merge c branch58 branch78 pass58 pass78

def branch80 := branch39 ++ branch79
theorem pass80 : branch80.all c.good = true :=
  Fast.Guard.merge c branch39 branch79 pass39 pass79

def branch81 := batch82 ++ batch83
theorem pass81 : branch81.all c.good = true :=
  Fast.Guard.merge c batch82 batch83 price82 price83

def branch82 := batch85 ++ batch86
theorem pass82 : branch82.all c.good = true :=
  Fast.Guard.merge c batch85 batch86 price85 price86

def branch83 := batch84 ++ branch82
theorem pass83 : branch83.all c.good = true :=
  Fast.Guard.merge c batch84 branch82 price84 pass82

def branch84 := branch81 ++ branch83
theorem pass84 : branch84.all c.good = true :=
  Fast.Guard.merge c branch81 branch83 pass81 pass83

def branch85 := batch87 ++ batch88
theorem pass85 : branch85.all c.good = true :=
  Fast.Guard.merge c batch87 batch88 price87 price88

def branch86 := batch90 ++ batch91
theorem pass86 : branch86.all c.good = true :=
  Fast.Guard.merge c batch90 batch91 price90 price91

def branch87 := batch89 ++ branch86
theorem pass87 : branch87.all c.good = true :=
  Fast.Guard.merge c batch89 branch86 price89 pass86

def branch88 := branch85 ++ branch87
theorem pass88 : branch88.all c.good = true :=
  Fast.Guard.merge c branch85 branch87 pass85 pass87

def branch89 := branch84 ++ branch88
theorem pass89 : branch89.all c.good = true :=
  Fast.Guard.merge c branch84 branch88 pass84 pass88

def branch90 := batch92 ++ batch93
theorem pass90 : branch90.all c.good = true :=
  Fast.Guard.merge c batch92 batch93 price92 price93

def branch91 := batch95 ++ batch96
theorem pass91 : branch91.all c.good = true :=
  Fast.Guard.merge c batch95 batch96 price95 price96

def branch92 := batch94 ++ branch91
theorem pass92 : branch92.all c.good = true :=
  Fast.Guard.merge c batch94 branch91 price94 pass91

def branch93 := branch90 ++ branch92
theorem pass93 : branch93.all c.good = true :=
  Fast.Guard.merge c branch90 branch92 pass90 pass92

def branch94 := batch97 ++ batch98
theorem pass94 : branch94.all c.good = true :=
  Fast.Guard.merge c batch97 batch98 price97 price98

def branch95 := batch100 ++ batch101
theorem pass95 : branch95.all c.good = true :=
  Fast.Guard.merge c batch100 batch101 price100 price101

def branch96 := batch99 ++ branch95
theorem pass96 : branch96.all c.good = true :=
  Fast.Guard.merge c batch99 branch95 price99 pass95

def branch97 := branch94 ++ branch96
theorem pass97 : branch97.all c.good = true :=
  Fast.Guard.merge c branch94 branch96 pass94 pass96

def branch98 := branch93 ++ branch97
theorem pass98 : branch98.all c.good = true :=
  Fast.Guard.merge c branch93 branch97 pass93 pass97

def branch99 := branch89 ++ branch98
theorem pass99 : branch99.all c.good = true :=
  Fast.Guard.merge c branch89 branch98 pass89 pass98

def branch100 := batch102 ++ batch103
theorem pass100 : branch100.all c.good = true :=
  Fast.Guard.merge c batch102 batch103 price102 price103

def branch101 := batch105 ++ batch106
theorem pass101 : branch101.all c.good = true :=
  Fast.Guard.merge c batch105 batch106 price105 price106

def branch102 := batch104 ++ branch101
theorem pass102 : branch102.all c.good = true :=
  Fast.Guard.merge c batch104 branch101 price104 pass101

def branch103 := branch100 ++ branch102
theorem pass103 : branch103.all c.good = true :=
  Fast.Guard.merge c branch100 branch102 pass100 pass102

def branch104 := batch107 ++ batch108
theorem pass104 : branch104.all c.good = true :=
  Fast.Guard.merge c batch107 batch108 price107 price108

def branch105 := batch110 ++ batch111
theorem pass105 : branch105.all c.good = true :=
  Fast.Guard.merge c batch110 batch111 price110 price111

def branch106 := batch109 ++ branch105
theorem pass106 : branch106.all c.good = true :=
  Fast.Guard.merge c batch109 branch105 price109 pass105

def branch107 := branch104 ++ branch106
theorem pass107 : branch107.all c.good = true :=
  Fast.Guard.merge c branch104 branch106 pass104 pass106

def branch108 := branch103 ++ branch107
theorem pass108 : branch108.all c.good = true :=
  Fast.Guard.merge c branch103 branch107 pass103 pass107

def branch109 := batch112 ++ batch113
theorem pass109 : branch109.all c.good = true :=
  Fast.Guard.merge c batch112 batch113 price112 price113

def branch110 := batch115 ++ batch116
theorem pass110 : branch110.all c.good = true :=
  Fast.Guard.merge c batch115 batch116 price115 price116

def branch111 := batch114 ++ branch110
theorem pass111 : branch111.all c.good = true :=
  Fast.Guard.merge c batch114 branch110 price114 pass110

def branch112 := branch109 ++ branch111
theorem pass112 : branch112.all c.good = true :=
  Fast.Guard.merge c branch109 branch111 pass109 pass111

def branch113 := batch118 ++ batch119
theorem pass113 : branch113.all c.good = true :=
  Fast.Guard.merge c batch118 batch119 price118 price119

def branch114 := batch117 ++ branch113
theorem pass114 : branch114.all c.good = true :=
  Fast.Guard.merge c batch117 branch113 price117 pass113

def branch115 := batch121 ++ batch122
theorem pass115 : branch115.all c.good = true :=
  Fast.Guard.merge c batch121 batch122 price121 price122

def branch116 := batch120 ++ branch115
theorem pass116 : branch116.all c.good = true :=
  Fast.Guard.merge c batch120 branch115 price120 pass115

def branch117 := branch114 ++ branch116
theorem pass117 : branch117.all c.good = true :=
  Fast.Guard.merge c branch114 branch116 pass114 pass116

def branch118 := branch112 ++ branch117
theorem pass118 : branch118.all c.good = true :=
  Fast.Guard.merge c branch112 branch117 pass112 pass117

def branch119 := branch108 ++ branch118
theorem pass119 : branch119.all c.good = true :=
  Fast.Guard.merge c branch108 branch118 pass108 pass118

def branch120 := branch99 ++ branch119
theorem pass120 : branch120.all c.good = true :=
  Fast.Guard.merge c branch99 branch119 pass99 pass119

def branch121 := batch123 ++ batch124
theorem pass121 : branch121.all c.good = true :=
  Fast.Guard.merge c batch123 batch124 price123 price124

def branch122 := batch126 ++ batch127
theorem pass122 : branch122.all c.good = true :=
  Fast.Guard.merge c batch126 batch127 price126 price127

def branch123 := batch125 ++ branch122
theorem pass123 : branch123.all c.good = true :=
  Fast.Guard.merge c batch125 branch122 price125 pass122

def branch124 := branch121 ++ branch123
theorem pass124 : branch124.all c.good = true :=
  Fast.Guard.merge c branch121 branch123 pass121 pass123

def branch125 := batch128 ++ batch129
theorem pass125 : branch125.all c.good = true :=
  Fast.Guard.merge c batch128 batch129 price128 price129

def branch126 := batch131 ++ batch132
theorem pass126 : branch126.all c.good = true :=
  Fast.Guard.merge c batch131 batch132 price131 price132

def branch127 := batch130 ++ branch126
theorem pass127 : branch127.all c.good = true :=
  Fast.Guard.merge c batch130 branch126 price130 pass126

def branch128 := branch125 ++ branch127
theorem pass128 : branch128.all c.good = true :=
  Fast.Guard.merge c branch125 branch127 pass125 pass127

def branch129 := branch124 ++ branch128
theorem pass129 : branch129.all c.good = true :=
  Fast.Guard.merge c branch124 branch128 pass124 pass128

def branch130 := batch133 ++ batch134
theorem pass130 : branch130.all c.good = true :=
  Fast.Guard.merge c batch133 batch134 price133 price134

def branch131 := batch136 ++ batch137
theorem pass131 : branch131.all c.good = true :=
  Fast.Guard.merge c batch136 batch137 price136 price137

def branch132 := batch135 ++ branch131
theorem pass132 : branch132.all c.good = true :=
  Fast.Guard.merge c batch135 branch131 price135 pass131

def branch133 := branch130 ++ branch132
theorem pass133 : branch133.all c.good = true :=
  Fast.Guard.merge c branch130 branch132 pass130 pass132

def branch134 := batch138 ++ batch139
theorem pass134 : branch134.all c.good = true :=
  Fast.Guard.merge c batch138 batch139 price138 price139

def branch135 := batch141 ++ batch142
theorem pass135 : branch135.all c.good = true :=
  Fast.Guard.merge c batch141 batch142 price141 price142

def branch136 := batch140 ++ branch135
theorem pass136 : branch136.all c.good = true :=
  Fast.Guard.merge c batch140 branch135 price140 pass135

def branch137 := branch134 ++ branch136
theorem pass137 : branch137.all c.good = true :=
  Fast.Guard.merge c branch134 branch136 pass134 pass136

def branch138 := branch133 ++ branch137
theorem pass138 : branch138.all c.good = true :=
  Fast.Guard.merge c branch133 branch137 pass133 pass137

def branch139 := branch129 ++ branch138
theorem pass139 : branch139.all c.good = true :=
  Fast.Guard.merge c branch129 branch138 pass129 pass138

def branch140 := batch143 ++ batch144
theorem pass140 : branch140.all c.good = true :=
  Fast.Guard.merge c batch143 batch144 price143 price144

def branch141 := batch146 ++ batch147
theorem pass141 : branch141.all c.good = true :=
  Fast.Guard.merge c batch146 batch147 price146 price147

def branch142 := batch145 ++ branch141
theorem pass142 : branch142.all c.good = true :=
  Fast.Guard.merge c batch145 branch141 price145 pass141

def branch143 := branch140 ++ branch142
theorem pass143 : branch143.all c.good = true :=
  Fast.Guard.merge c branch140 branch142 pass140 pass142

def branch144 := batch148 ++ batch149
theorem pass144 : branch144.all c.good = true :=
  Fast.Guard.merge c batch148 batch149 price148 price149

def branch145 := batch151 ++ batch152
theorem pass145 : branch145.all c.good = true :=
  Fast.Guard.merge c batch151 batch152 price151 price152

def branch146 := batch150 ++ branch145
theorem pass146 : branch146.all c.good = true :=
  Fast.Guard.merge c batch150 branch145 price150 pass145

def branch147 := branch144 ++ branch146
theorem pass147 : branch147.all c.good = true :=
  Fast.Guard.merge c branch144 branch146 pass144 pass146

def branch148 := branch143 ++ branch147
theorem pass148 : branch148.all c.good = true :=
  Fast.Guard.merge c branch143 branch147 pass143 pass147

def branch149 := batch153 ++ batch154
theorem pass149 : branch149.all c.good = true :=
  Fast.Guard.merge c batch153 batch154 price153 price154

def branch150 := batch156 ++ batch157
theorem pass150 : branch150.all c.good = true :=
  Fast.Guard.merge c batch156 batch157 price156 price157

def branch151 := batch155 ++ branch150
theorem pass151 : branch151.all c.good = true :=
  Fast.Guard.merge c batch155 branch150 price155 pass150

def branch152 := branch149 ++ branch151
theorem pass152 : branch152.all c.good = true :=
  Fast.Guard.merge c branch149 branch151 pass149 pass151

def branch153 := batch159 ++ batch160
theorem pass153 : branch153.all c.good = true :=
  Fast.Guard.merge c batch159 batch160 price159 price160

def branch154 := batch158 ++ branch153
theorem pass154 : branch154.all c.good = true :=
  Fast.Guard.merge c batch158 branch153 price158 pass153

def branch155 := batch162 ++ batch163
theorem pass155 : branch155.all c.good = true :=
  Fast.Guard.merge c batch162 batch163 price162 price163

def branch156 := batch161 ++ branch155
theorem pass156 : branch156.all c.good = true :=
  Fast.Guard.merge c batch161 branch155 price161 pass155

def branch157 := branch154 ++ branch156
theorem pass157 : branch157.all c.good = true :=
  Fast.Guard.merge c branch154 branch156 pass154 pass156

def branch158 := branch152 ++ branch157
theorem pass158 : branch158.all c.good = true :=
  Fast.Guard.merge c branch152 branch157 pass152 pass157

def branch159 := branch148 ++ branch158
theorem pass159 : branch159.all c.good = true :=
  Fast.Guard.merge c branch148 branch158 pass148 pass158

def branch160 := branch139 ++ branch159
theorem pass160 : branch160.all c.good = true :=
  Fast.Guard.merge c branch139 branch159 pass139 pass159

def branch161 := branch120 ++ branch160
theorem pass161 : branch161.all c.good = true :=
  Fast.Guard.merge c branch120 branch160 pass120 pass160

def branch162 := branch80 ++ branch161
theorem pass162 : branch162.all c.good = true :=
  Fast.Guard.merge c branch80 branch161 pass80 pass161

def branch163 := batch164 ++ batch165
theorem pass163 : branch163.all c.good = true :=
  Fast.Guard.merge c batch164 batch165 price164 price165

def branch164 := batch167 ++ batch168
theorem pass164 : branch164.all c.good = true :=
  Fast.Guard.merge c batch167 batch168 price167 price168

def branch165 := batch166 ++ branch164
theorem pass165 : branch165.all c.good = true :=
  Fast.Guard.merge c batch166 branch164 price166 pass164

def branch166 := branch163 ++ branch165
theorem pass166 : branch166.all c.good = true :=
  Fast.Guard.merge c branch163 branch165 pass163 pass165

def branch167 := batch169 ++ batch170
theorem pass167 : branch167.all c.good = true :=
  Fast.Guard.merge c batch169 batch170 price169 price170

def branch168 := batch172 ++ batch173
theorem pass168 : branch168.all c.good = true :=
  Fast.Guard.merge c batch172 batch173 price172 price173

def branch169 := batch171 ++ branch168
theorem pass169 : branch169.all c.good = true :=
  Fast.Guard.merge c batch171 branch168 price171 pass168

def branch170 := branch167 ++ branch169
theorem pass170 : branch170.all c.good = true :=
  Fast.Guard.merge c branch167 branch169 pass167 pass169

def branch171 := branch166 ++ branch170
theorem pass171 : branch171.all c.good = true :=
  Fast.Guard.merge c branch166 branch170 pass166 pass170

def branch172 := batch174 ++ batch175
theorem pass172 : branch172.all c.good = true :=
  Fast.Guard.merge c batch174 batch175 price174 price175

def branch173 := batch177 ++ batch178
theorem pass173 : branch173.all c.good = true :=
  Fast.Guard.merge c batch177 batch178 price177 price178

def branch174 := batch176 ++ branch173
theorem pass174 : branch174.all c.good = true :=
  Fast.Guard.merge c batch176 branch173 price176 pass173

def branch175 := branch172 ++ branch174
theorem pass175 : branch175.all c.good = true :=
  Fast.Guard.merge c branch172 branch174 pass172 pass174

def branch176 := batch179 ++ batch180
theorem pass176 : branch176.all c.good = true :=
  Fast.Guard.merge c batch179 batch180 price179 price180

def branch177 := batch182 ++ batch183
theorem pass177 : branch177.all c.good = true :=
  Fast.Guard.merge c batch182 batch183 price182 price183

def branch178 := batch181 ++ branch177
theorem pass178 : branch178.all c.good = true :=
  Fast.Guard.merge c batch181 branch177 price181 pass177

def branch179 := branch176 ++ branch178
theorem pass179 : branch179.all c.good = true :=
  Fast.Guard.merge c branch176 branch178 pass176 pass178

def branch180 := branch175 ++ branch179
theorem pass180 : branch180.all c.good = true :=
  Fast.Guard.merge c branch175 branch179 pass175 pass179

def branch181 := branch171 ++ branch180
theorem pass181 : branch181.all c.good = true :=
  Fast.Guard.merge c branch171 branch180 pass171 pass180

def branch182 := batch184 ++ batch185
theorem pass182 : branch182.all c.good = true :=
  Fast.Guard.merge c batch184 batch185 price184 price185

def branch183 := batch187 ++ batch188
theorem pass183 : branch183.all c.good = true :=
  Fast.Guard.merge c batch187 batch188 price187 price188

def branch184 := batch186 ++ branch183
theorem pass184 : branch184.all c.good = true :=
  Fast.Guard.merge c batch186 branch183 price186 pass183

def branch185 := branch182 ++ branch184
theorem pass185 : branch185.all c.good = true :=
  Fast.Guard.merge c branch182 branch184 pass182 pass184

def branch186 := batch189 ++ batch190
theorem pass186 : branch186.all c.good = true :=
  Fast.Guard.merge c batch189 batch190 price189 price190

def branch187 := batch192 ++ batch193
theorem pass187 : branch187.all c.good = true :=
  Fast.Guard.merge c batch192 batch193 price192 price193

def branch188 := batch191 ++ branch187
theorem pass188 : branch188.all c.good = true :=
  Fast.Guard.merge c batch191 branch187 price191 pass187

def branch189 := branch186 ++ branch188
theorem pass189 : branch189.all c.good = true :=
  Fast.Guard.merge c branch186 branch188 pass186 pass188

def branch190 := branch185 ++ branch189
theorem pass190 : branch190.all c.good = true :=
  Fast.Guard.merge c branch185 branch189 pass185 pass189

def branch191 := batch194 ++ batch195
theorem pass191 : branch191.all c.good = true :=
  Fast.Guard.merge c batch194 batch195 price194 price195

def branch192 := batch197 ++ batch198
theorem pass192 : branch192.all c.good = true :=
  Fast.Guard.merge c batch197 batch198 price197 price198

def branch193 := batch196 ++ branch192
theorem pass193 : branch193.all c.good = true :=
  Fast.Guard.merge c batch196 branch192 price196 pass192

def branch194 := branch191 ++ branch193
theorem pass194 : branch194.all c.good = true :=
  Fast.Guard.merge c branch191 branch193 pass191 pass193

def branch195 := batch200 ++ batch201
theorem pass195 : branch195.all c.good = true :=
  Fast.Guard.merge c batch200 batch201 price200 price201

def branch196 := batch199 ++ branch195
theorem pass196 : branch196.all c.good = true :=
  Fast.Guard.merge c batch199 branch195 price199 pass195

def branch197 := batch203 ++ batch204
theorem pass197 : branch197.all c.good = true :=
  Fast.Guard.merge c batch203 batch204 price203 price204

def branch198 := batch202 ++ branch197
theorem pass198 : branch198.all c.good = true :=
  Fast.Guard.merge c batch202 branch197 price202 pass197

def branch199 := branch196 ++ branch198
theorem pass199 : branch199.all c.good = true :=
  Fast.Guard.merge c branch196 branch198 pass196 pass198

def branch200 := branch194 ++ branch199
theorem pass200 : branch200.all c.good = true :=
  Fast.Guard.merge c branch194 branch199 pass194 pass199

def branch201 := branch190 ++ branch200
theorem pass201 : branch201.all c.good = true :=
  Fast.Guard.merge c branch190 branch200 pass190 pass200

def branch202 := branch181 ++ branch201
theorem pass202 : branch202.all c.good = true :=
  Fast.Guard.merge c branch181 branch201 pass181 pass201

def branch203 := batch205 ++ batch206
theorem pass203 : branch203.all c.good = true :=
  Fast.Guard.merge c batch205 batch206 price205 price206

def branch204 := batch208 ++ batch209
theorem pass204 : branch204.all c.good = true :=
  Fast.Guard.merge c batch208 batch209 price208 price209

def branch205 := batch207 ++ branch204
theorem pass205 : branch205.all c.good = true :=
  Fast.Guard.merge c batch207 branch204 price207 pass204

def branch206 := branch203 ++ branch205
theorem pass206 : branch206.all c.good = true :=
  Fast.Guard.merge c branch203 branch205 pass203 pass205

def branch207 := batch210 ++ batch211
theorem pass207 : branch207.all c.good = true :=
  Fast.Guard.merge c batch210 batch211 price210 price211

def branch208 := batch213 ++ batch214
theorem pass208 : branch208.all c.good = true :=
  Fast.Guard.merge c batch213 batch214 price213 price214

def branch209 := batch212 ++ branch208
theorem pass209 : branch209.all c.good = true :=
  Fast.Guard.merge c batch212 branch208 price212 pass208

def branch210 := branch207 ++ branch209
theorem pass210 : branch210.all c.good = true :=
  Fast.Guard.merge c branch207 branch209 pass207 pass209

def branch211 := branch206 ++ branch210
theorem pass211 : branch211.all c.good = true :=
  Fast.Guard.merge c branch206 branch210 pass206 pass210

def branch212 := batch215 ++ batch216
theorem pass212 : branch212.all c.good = true :=
  Fast.Guard.merge c batch215 batch216 price215 price216

def branch213 := batch218 ++ batch219
theorem pass213 : branch213.all c.good = true :=
  Fast.Guard.merge c batch218 batch219 price218 price219

def branch214 := batch217 ++ branch213
theorem pass214 : branch214.all c.good = true :=
  Fast.Guard.merge c batch217 branch213 price217 pass213

def branch215 := branch212 ++ branch214
theorem pass215 : branch215.all c.good = true :=
  Fast.Guard.merge c branch212 branch214 pass212 pass214

def branch216 := batch220 ++ batch221
theorem pass216 : branch216.all c.good = true :=
  Fast.Guard.merge c batch220 batch221 price220 price221

def branch217 := batch223 ++ batch224
theorem pass217 : branch217.all c.good = true :=
  Fast.Guard.merge c batch223 batch224 price223 price224

def branch218 := batch222 ++ branch217
theorem pass218 : branch218.all c.good = true :=
  Fast.Guard.merge c batch222 branch217 price222 pass217

def branch219 := branch216 ++ branch218
theorem pass219 : branch219.all c.good = true :=
  Fast.Guard.merge c branch216 branch218 pass216 pass218

def branch220 := branch215 ++ branch219
theorem pass220 : branch220.all c.good = true :=
  Fast.Guard.merge c branch215 branch219 pass215 pass219

def branch221 := branch211 ++ branch220
theorem pass221 : branch221.all c.good = true :=
  Fast.Guard.merge c branch211 branch220 pass211 pass220

def branch222 := batch225 ++ batch226
theorem pass222 : branch222.all c.good = true :=
  Fast.Guard.merge c batch225 batch226 price225 price226

def branch223 := batch228 ++ batch229
theorem pass223 : branch223.all c.good = true :=
  Fast.Guard.merge c batch228 batch229 price228 price229

def branch224 := batch227 ++ branch223
theorem pass224 : branch224.all c.good = true :=
  Fast.Guard.merge c batch227 branch223 price227 pass223

def branch225 := branch222 ++ branch224
theorem pass225 : branch225.all c.good = true :=
  Fast.Guard.merge c branch222 branch224 pass222 pass224

def branch226 := batch230 ++ batch231
theorem pass226 : branch226.all c.good = true :=
  Fast.Guard.merge c batch230 batch231 price230 price231

def branch227 := batch233 ++ batch234
theorem pass227 : branch227.all c.good = true :=
  Fast.Guard.merge c batch233 batch234 price233 price234

def branch228 := batch232 ++ branch227
theorem pass228 : branch228.all c.good = true :=
  Fast.Guard.merge c batch232 branch227 price232 pass227

def branch229 := branch226 ++ branch228
theorem pass229 : branch229.all c.good = true :=
  Fast.Guard.merge c branch226 branch228 pass226 pass228

def branch230 := branch225 ++ branch229
theorem pass230 : branch230.all c.good = true :=
  Fast.Guard.merge c branch225 branch229 pass225 pass229

def branch231 := batch235 ++ batch236
theorem pass231 : branch231.all c.good = true :=
  Fast.Guard.merge c batch235 batch236 price235 price236

def branch232 := batch238 ++ batch239
theorem pass232 : branch232.all c.good = true :=
  Fast.Guard.merge c batch238 batch239 price238 price239

def branch233 := batch237 ++ branch232
theorem pass233 : branch233.all c.good = true :=
  Fast.Guard.merge c batch237 branch232 price237 pass232

def branch234 := branch231 ++ branch233
theorem pass234 : branch234.all c.good = true :=
  Fast.Guard.merge c branch231 branch233 pass231 pass233

def branch235 := batch241 ++ batch242
theorem pass235 : branch235.all c.good = true :=
  Fast.Guard.merge c batch241 batch242 price241 price242

def branch236 := batch240 ++ branch235
theorem pass236 : branch236.all c.good = true :=
  Fast.Guard.merge c batch240 branch235 price240 pass235

def branch237 := batch244 ++ batch245
theorem pass237 : branch237.all c.good = true :=
  Fast.Guard.merge c batch244 batch245 price244 price245

def branch238 := batch243 ++ branch237
theorem pass238 : branch238.all c.good = true :=
  Fast.Guard.merge c batch243 branch237 price243 pass237

def branch239 := branch236 ++ branch238
theorem pass239 : branch239.all c.good = true :=
  Fast.Guard.merge c branch236 branch238 pass236 pass238

def branch240 := branch234 ++ branch239
theorem pass240 : branch240.all c.good = true :=
  Fast.Guard.merge c branch234 branch239 pass234 pass239

def branch241 := branch230 ++ branch240
theorem pass241 : branch241.all c.good = true :=
  Fast.Guard.merge c branch230 branch240 pass230 pass240

def branch242 := branch221 ++ branch241
theorem pass242 : branch242.all c.good = true :=
  Fast.Guard.merge c branch221 branch241 pass221 pass241

def branch243 := branch202 ++ branch242
theorem pass243 : branch243.all c.good = true :=
  Fast.Guard.merge c branch202 branch242 pass202 pass242

def branch244 := batch246 ++ batch247
theorem pass244 : branch244.all c.good = true :=
  Fast.Guard.merge c batch246 batch247 price246 price247

def branch245 := batch249 ++ batch250
theorem pass245 : branch245.all c.good = true :=
  Fast.Guard.merge c batch249 batch250 price249 price250

def branch246 := batch248 ++ branch245
theorem pass246 : branch246.all c.good = true :=
  Fast.Guard.merge c batch248 branch245 price248 pass245

def branch247 := branch244 ++ branch246
theorem pass247 : branch247.all c.good = true :=
  Fast.Guard.merge c branch244 branch246 pass244 pass246

def branch248 := batch251 ++ batch252
theorem pass248 : branch248.all c.good = true :=
  Fast.Guard.merge c batch251 batch252 price251 price252

def branch249 := batch254 ++ batch255
theorem pass249 : branch249.all c.good = true :=
  Fast.Guard.merge c batch254 batch255 price254 price255

def branch250 := batch253 ++ branch249
theorem pass250 : branch250.all c.good = true :=
  Fast.Guard.merge c batch253 branch249 price253 pass249

def branch251 := branch248 ++ branch250
theorem pass251 : branch251.all c.good = true :=
  Fast.Guard.merge c branch248 branch250 pass248 pass250

def branch252 := branch247 ++ branch251
theorem pass252 : branch252.all c.good = true :=
  Fast.Guard.merge c branch247 branch251 pass247 pass251

def branch253 := batch256 ++ batch257
theorem pass253 : branch253.all c.good = true :=
  Fast.Guard.merge c batch256 batch257 price256 price257

def branch254 := batch259 ++ batch260
theorem pass254 : branch254.all c.good = true :=
  Fast.Guard.merge c batch259 batch260 price259 price260

def branch255 := batch258 ++ branch254
theorem pass255 : branch255.all c.good = true :=
  Fast.Guard.merge c batch258 branch254 price258 pass254

def branch256 := branch253 ++ branch255
theorem pass256 : branch256.all c.good = true :=
  Fast.Guard.merge c branch253 branch255 pass253 pass255

def branch257 := batch261 ++ batch262
theorem pass257 : branch257.all c.good = true :=
  Fast.Guard.merge c batch261 batch262 price261 price262

def branch258 := batch264 ++ batch265
theorem pass258 : branch258.all c.good = true :=
  Fast.Guard.merge c batch264 batch265 price264 price265

def branch259 := batch263 ++ branch258
theorem pass259 : branch259.all c.good = true :=
  Fast.Guard.merge c batch263 branch258 price263 pass258

def branch260 := branch257 ++ branch259
theorem pass260 : branch260.all c.good = true :=
  Fast.Guard.merge c branch257 branch259 pass257 pass259

def branch261 := branch256 ++ branch260
theorem pass261 : branch261.all c.good = true :=
  Fast.Guard.merge c branch256 branch260 pass256 pass260

def branch262 := branch252 ++ branch261
theorem pass262 : branch262.all c.good = true :=
  Fast.Guard.merge c branch252 branch261 pass252 pass261

def branch263 := batch266 ++ batch267
theorem pass263 : branch263.all c.good = true :=
  Fast.Guard.merge c batch266 batch267 price266 price267

def branch264 := batch269 ++ batch270
theorem pass264 : branch264.all c.good = true :=
  Fast.Guard.merge c batch269 batch270 price269 price270

def branch265 := batch268 ++ branch264
theorem pass265 : branch265.all c.good = true :=
  Fast.Guard.merge c batch268 branch264 price268 pass264

def branch266 := branch263 ++ branch265
theorem pass266 : branch266.all c.good = true :=
  Fast.Guard.merge c branch263 branch265 pass263 pass265

def branch267 := batch271 ++ batch272
theorem pass267 : branch267.all c.good = true :=
  Fast.Guard.merge c batch271 batch272 price271 price272

def branch268 := batch274 ++ batch275
theorem pass268 : branch268.all c.good = true :=
  Fast.Guard.merge c batch274 batch275 price274 price275

def branch269 := batch273 ++ branch268
theorem pass269 : branch269.all c.good = true :=
  Fast.Guard.merge c batch273 branch268 price273 pass268

def branch270 := branch267 ++ branch269
theorem pass270 : branch270.all c.good = true :=
  Fast.Guard.merge c branch267 branch269 pass267 pass269

def branch271 := branch266 ++ branch270
theorem pass271 : branch271.all c.good = true :=
  Fast.Guard.merge c branch266 branch270 pass266 pass270

def branch272 := batch276 ++ batch277
theorem pass272 : branch272.all c.good = true :=
  Fast.Guard.merge c batch276 batch277 price276 price277

def branch273 := batch279 ++ batch280
theorem pass273 : branch273.all c.good = true :=
  Fast.Guard.merge c batch279 batch280 price279 price280

def branch274 := batch278 ++ branch273
theorem pass274 : branch274.all c.good = true :=
  Fast.Guard.merge c batch278 branch273 price278 pass273

def branch275 := branch272 ++ branch274
theorem pass275 : branch275.all c.good = true :=
  Fast.Guard.merge c branch272 branch274 pass272 pass274

def branch276 := batch282 ++ batch283
theorem pass276 : branch276.all c.good = true :=
  Fast.Guard.merge c batch282 batch283 price282 price283

def branch277 := batch281 ++ branch276
theorem pass277 : branch277.all c.good = true :=
  Fast.Guard.merge c batch281 branch276 price281 pass276

def branch278 := batch285 ++ batch286
theorem pass278 : branch278.all c.good = true :=
  Fast.Guard.merge c batch285 batch286 price285 price286

def branch279 := batch284 ++ branch278
theorem pass279 : branch279.all c.good = true :=
  Fast.Guard.merge c batch284 branch278 price284 pass278

def branch280 := branch277 ++ branch279
theorem pass280 : branch280.all c.good = true :=
  Fast.Guard.merge c branch277 branch279 pass277 pass279

def branch281 := branch275 ++ branch280
theorem pass281 : branch281.all c.good = true :=
  Fast.Guard.merge c branch275 branch280 pass275 pass280

def branch282 := branch271 ++ branch281
theorem pass282 : branch282.all c.good = true :=
  Fast.Guard.merge c branch271 branch281 pass271 pass281

def branch283 := branch262 ++ branch282
theorem pass283 : branch283.all c.good = true :=
  Fast.Guard.merge c branch262 branch282 pass262 pass282

def branch284 := batch287 ++ batch288
theorem pass284 : branch284.all c.good = true :=
  Fast.Guard.merge c batch287 batch288 price287 price288

def branch285 := batch290 ++ batch291
theorem pass285 : branch285.all c.good = true :=
  Fast.Guard.merge c batch290 batch291 price290 price291

def branch286 := batch289 ++ branch285
theorem pass286 : branch286.all c.good = true :=
  Fast.Guard.merge c batch289 branch285 price289 pass285

def branch287 := branch284 ++ branch286
theorem pass287 : branch287.all c.good = true :=
  Fast.Guard.merge c branch284 branch286 pass284 pass286

def branch288 := batch292 ++ batch293
theorem pass288 : branch288.all c.good = true :=
  Fast.Guard.merge c batch292 batch293 price292 price293

def branch289 := batch295 ++ batch296
theorem pass289 : branch289.all c.good = true :=
  Fast.Guard.merge c batch295 batch296 price295 price296

def branch290 := batch294 ++ branch289
theorem pass290 : branch290.all c.good = true :=
  Fast.Guard.merge c batch294 branch289 price294 pass289

def branch291 := branch288 ++ branch290
theorem pass291 : branch291.all c.good = true :=
  Fast.Guard.merge c branch288 branch290 pass288 pass290

def branch292 := branch287 ++ branch291
theorem pass292 : branch292.all c.good = true :=
  Fast.Guard.merge c branch287 branch291 pass287 pass291

def branch293 := batch297 ++ batch298
theorem pass293 : branch293.all c.good = true :=
  Fast.Guard.merge c batch297 batch298 price297 price298

def branch294 := batch300 ++ batch301
theorem pass294 : branch294.all c.good = true :=
  Fast.Guard.merge c batch300 batch301 price300 price301

def branch295 := batch299 ++ branch294
theorem pass295 : branch295.all c.good = true :=
  Fast.Guard.merge c batch299 branch294 price299 pass294

def branch296 := branch293 ++ branch295
theorem pass296 : branch296.all c.good = true :=
  Fast.Guard.merge c branch293 branch295 pass293 pass295

def branch297 := batch302 ++ batch303
theorem pass297 : branch297.all c.good = true :=
  Fast.Guard.merge c batch302 batch303 price302 price303

def branch298 := batch305 ++ batch306
theorem pass298 : branch298.all c.good = true :=
  Fast.Guard.merge c batch305 batch306 price305 price306

def branch299 := batch304 ++ branch298
theorem pass299 : branch299.all c.good = true :=
  Fast.Guard.merge c batch304 branch298 price304 pass298

def branch300 := branch297 ++ branch299
theorem pass300 : branch300.all c.good = true :=
  Fast.Guard.merge c branch297 branch299 pass297 pass299

def branch301 := branch296 ++ branch300
theorem pass301 : branch301.all c.good = true :=
  Fast.Guard.merge c branch296 branch300 pass296 pass300

def branch302 := branch292 ++ branch301
theorem pass302 : branch302.all c.good = true :=
  Fast.Guard.merge c branch292 branch301 pass292 pass301

def branch303 := batch307 ++ batch308
theorem pass303 : branch303.all c.good = true :=
  Fast.Guard.merge c batch307 batch308 price307 price308

def branch304 := batch310 ++ batch311
theorem pass304 : branch304.all c.good = true :=
  Fast.Guard.merge c batch310 batch311 price310 price311

def branch305 := batch309 ++ branch304
theorem pass305 : branch305.all c.good = true :=
  Fast.Guard.merge c batch309 branch304 price309 pass304

def branch306 := branch303 ++ branch305
theorem pass306 : branch306.all c.good = true :=
  Fast.Guard.merge c branch303 branch305 pass303 pass305

def branch307 := batch312 ++ batch313
theorem pass307 : branch307.all c.good = true :=
  Fast.Guard.merge c batch312 batch313 price312 price313

def branch308 := batch315 ++ batch316
theorem pass308 : branch308.all c.good = true :=
  Fast.Guard.merge c batch315 batch316 price315 price316

def branch309 := batch314 ++ branch308
theorem pass309 : branch309.all c.good = true :=
  Fast.Guard.merge c batch314 branch308 price314 pass308

def branch310 := branch307 ++ branch309
theorem pass310 : branch310.all c.good = true :=
  Fast.Guard.merge c branch307 branch309 pass307 pass309

def branch311 := branch306 ++ branch310
theorem pass311 : branch311.all c.good = true :=
  Fast.Guard.merge c branch306 branch310 pass306 pass310

def branch312 := batch317 ++ batch318
theorem pass312 : branch312.all c.good = true :=
  Fast.Guard.merge c batch317 batch318 price317 price318

def branch313 := batch320 ++ batch321
theorem pass313 : branch313.all c.good = true :=
  Fast.Guard.merge c batch320 batch321 price320 price321

def branch314 := batch319 ++ branch313
theorem pass314 : branch314.all c.good = true :=
  Fast.Guard.merge c batch319 branch313 price319 pass313

def branch315 := branch312 ++ branch314
theorem pass315 : branch315.all c.good = true :=
  Fast.Guard.merge c branch312 branch314 pass312 pass314

def branch316 := batch323 ++ batch324
theorem pass316 : branch316.all c.good = true :=
  Fast.Guard.merge c batch323 batch324 price323 price324

def branch317 := batch322 ++ branch316
theorem pass317 : branch317.all c.good = true :=
  Fast.Guard.merge c batch322 branch316 price322 pass316

def branch318 := batch326 ++ batch327
theorem pass318 : branch318.all c.good = true :=
  Fast.Guard.merge c batch326 batch327 price326 price327

def branch319 := batch325 ++ branch318
theorem pass319 : branch319.all c.good = true :=
  Fast.Guard.merge c batch325 branch318 price325 pass318

def branch320 := branch317 ++ branch319
theorem pass320 : branch320.all c.good = true :=
  Fast.Guard.merge c branch317 branch319 pass317 pass319

def branch321 := branch315 ++ branch320
theorem pass321 : branch321.all c.good = true :=
  Fast.Guard.merge c branch315 branch320 pass315 pass320

def branch322 := branch311 ++ branch321
theorem pass322 : branch322.all c.good = true :=
  Fast.Guard.merge c branch311 branch321 pass311 pass321

def branch323 := branch302 ++ branch322
theorem pass323 : branch323.all c.good = true :=
  Fast.Guard.merge c branch302 branch322 pass302 pass322

def branch324 := branch283 ++ branch323
theorem pass324 : branch324.all c.good = true :=
  Fast.Guard.merge c branch283 branch323 pass283 pass323

def branch325 := branch243 ++ branch324
theorem pass325 : branch325.all c.good = true :=
  Fast.Guard.merge c branch243 branch324 pass243 pass324

def branch326 := branch162 ++ branch325
theorem pass326 : branch326.all c.good = true :=
  Fast.Guard.merge c branch162 branch325 pass162 pass325

def stream := branch326
theorem prices : stream.all c.good = true := pass326
theorem boxes : V34Batch.fast stream [V34Batch.initial] = true := by decide +kernel
theorem accepted : c.accepted stream = true := Fast.Guard.pass boxes prices
end T17.PilotE42
