import T17.TreeE17Rate000
import T17.TreeE17Rate001
import T17.TreeE17Rate002
import T17.TreeE17Rate003
import T17.TreeE17Rate004
import T17.TreeE17Rate005
import T17.TreeE17Rate006
import T17.TreeE17Rate007
import T17.TreeE17Rate008
import T17.TreeE17Rate009
import T17.TreeE17Rate010
import T17.TreeE17Rate011
import T17.TreeE17Rate012
import T17.TreeE17Rate013
import T17.TreeE17Rate014
import T17.TreeE17Rate015
import T17.TreeE17Rate016
import T17.TreeE17Rate017

namespace T17.PilotE17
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

def branch70 := batch71 ++ batch72
theorem pass70 : branch70.all c.good = true :=
  Fast.Guard.merge c batch71 batch72 price71 price72

def branch71 := batch73 ++ batch74
theorem pass71 : branch71.all c.good = true :=
  Fast.Guard.merge c batch73 batch74 price73 price74

def branch72 := branch70 ++ branch71
theorem pass72 : branch72.all c.good = true :=
  Fast.Guard.merge c branch70 branch71 pass70 pass71

def branch73 := batch75 ++ batch76
theorem pass73 : branch73.all c.good = true :=
  Fast.Guard.merge c batch75 batch76 price75 price76

def branch74 := batch77 ++ batch78
theorem pass74 : branch74.all c.good = true :=
  Fast.Guard.merge c batch77 batch78 price77 price78

def branch75 := branch73 ++ branch74
theorem pass75 : branch75.all c.good = true :=
  Fast.Guard.merge c branch73 branch74 pass73 pass74

def branch76 := branch72 ++ branch75
theorem pass76 : branch76.all c.good = true :=
  Fast.Guard.merge c branch72 branch75 pass72 pass75

def branch77 := batch79 ++ batch80
theorem pass77 : branch77.all c.good = true :=
  Fast.Guard.merge c batch79 batch80 price79 price80

def branch78 := batch81 ++ batch82
theorem pass78 : branch78.all c.good = true :=
  Fast.Guard.merge c batch81 batch82 price81 price82

def branch79 := branch77 ++ branch78
theorem pass79 : branch79.all c.good = true :=
  Fast.Guard.merge c branch77 branch78 pass77 pass78

def branch80 := batch83 ++ batch84
theorem pass80 : branch80.all c.good = true :=
  Fast.Guard.merge c batch83 batch84 price83 price84

def branch81 := batch86 ++ batch87
theorem pass81 : branch81.all c.good = true :=
  Fast.Guard.merge c batch86 batch87 price86 price87

def branch82 := batch85 ++ branch81
theorem pass82 : branch82.all c.good = true :=
  Fast.Guard.merge c batch85 branch81 price85 pass81

def branch83 := branch80 ++ branch82
theorem pass83 : branch83.all c.good = true :=
  Fast.Guard.merge c branch80 branch82 pass80 pass82

def branch84 := branch79 ++ branch83
theorem pass84 : branch84.all c.good = true :=
  Fast.Guard.merge c branch79 branch83 pass79 pass83

def branch85 := branch76 ++ branch84
theorem pass85 : branch85.all c.good = true :=
  Fast.Guard.merge c branch76 branch84 pass76 pass84

def branch86 := batch88 ++ batch89
theorem pass86 : branch86.all c.good = true :=
  Fast.Guard.merge c batch88 batch89 price88 price89

def branch87 := batch90 ++ batch91
theorem pass87 : branch87.all c.good = true :=
  Fast.Guard.merge c batch90 batch91 price90 price91

def branch88 := branch86 ++ branch87
theorem pass88 : branch88.all c.good = true :=
  Fast.Guard.merge c branch86 branch87 pass86 pass87

def branch89 := batch92 ++ batch93
theorem pass89 : branch89.all c.good = true :=
  Fast.Guard.merge c batch92 batch93 price92 price93

def branch90 := batch95 ++ batch96
theorem pass90 : branch90.all c.good = true :=
  Fast.Guard.merge c batch95 batch96 price95 price96

def branch91 := batch94 ++ branch90
theorem pass91 : branch91.all c.good = true :=
  Fast.Guard.merge c batch94 branch90 price94 pass90

def branch92 := branch89 ++ branch91
theorem pass92 : branch92.all c.good = true :=
  Fast.Guard.merge c branch89 branch91 pass89 pass91

def branch93 := branch88 ++ branch92
theorem pass93 : branch93.all c.good = true :=
  Fast.Guard.merge c branch88 branch92 pass88 pass92

def branch94 := batch97 ++ batch98
theorem pass94 : branch94.all c.good = true :=
  Fast.Guard.merge c batch97 batch98 price97 price98

def branch95 := batch99 ++ batch100
theorem pass95 : branch95.all c.good = true :=
  Fast.Guard.merge c batch99 batch100 price99 price100

def branch96 := branch94 ++ branch95
theorem pass96 : branch96.all c.good = true :=
  Fast.Guard.merge c branch94 branch95 pass94 pass95

def branch97 := batch101 ++ batch102
theorem pass97 : branch97.all c.good = true :=
  Fast.Guard.merge c batch101 batch102 price101 price102

def branch98 := batch104 ++ batch105
theorem pass98 : branch98.all c.good = true :=
  Fast.Guard.merge c batch104 batch105 price104 price105

def branch99 := batch103 ++ branch98
theorem pass99 : branch99.all c.good = true :=
  Fast.Guard.merge c batch103 branch98 price103 pass98

def branch100 := branch97 ++ branch99
theorem pass100 : branch100.all c.good = true :=
  Fast.Guard.merge c branch97 branch99 pass97 pass99

def branch101 := branch96 ++ branch100
theorem pass101 : branch101.all c.good = true :=
  Fast.Guard.merge c branch96 branch100 pass96 pass100

def branch102 := branch93 ++ branch101
theorem pass102 : branch102.all c.good = true :=
  Fast.Guard.merge c branch93 branch101 pass93 pass101

def branch103 := branch85 ++ branch102
theorem pass103 : branch103.all c.good = true :=
  Fast.Guard.merge c branch85 branch102 pass85 pass102

def branch104 := batch106 ++ batch107
theorem pass104 : branch104.all c.good = true :=
  Fast.Guard.merge c batch106 batch107 price106 price107

def branch105 := batch108 ++ batch109
theorem pass105 : branch105.all c.good = true :=
  Fast.Guard.merge c batch108 batch109 price108 price109

def branch106 := branch104 ++ branch105
theorem pass106 : branch106.all c.good = true :=
  Fast.Guard.merge c branch104 branch105 pass104 pass105

def branch107 := batch110 ++ batch111
theorem pass107 : branch107.all c.good = true :=
  Fast.Guard.merge c batch110 batch111 price110 price111

def branch108 := batch113 ++ batch114
theorem pass108 : branch108.all c.good = true :=
  Fast.Guard.merge c batch113 batch114 price113 price114

def branch109 := batch112 ++ branch108
theorem pass109 : branch109.all c.good = true :=
  Fast.Guard.merge c batch112 branch108 price112 pass108

def branch110 := branch107 ++ branch109
theorem pass110 : branch110.all c.good = true :=
  Fast.Guard.merge c branch107 branch109 pass107 pass109

def branch111 := branch106 ++ branch110
theorem pass111 : branch111.all c.good = true :=
  Fast.Guard.merge c branch106 branch110 pass106 pass110

def branch112 := batch115 ++ batch116
theorem pass112 : branch112.all c.good = true :=
  Fast.Guard.merge c batch115 batch116 price115 price116

def branch113 := batch117 ++ batch118
theorem pass113 : branch113.all c.good = true :=
  Fast.Guard.merge c batch117 batch118 price117 price118

def branch114 := branch112 ++ branch113
theorem pass114 : branch114.all c.good = true :=
  Fast.Guard.merge c branch112 branch113 pass112 pass113

def branch115 := batch119 ++ batch120
theorem pass115 : branch115.all c.good = true :=
  Fast.Guard.merge c batch119 batch120 price119 price120

def branch116 := batch122 ++ batch123
theorem pass116 : branch116.all c.good = true :=
  Fast.Guard.merge c batch122 batch123 price122 price123

def branch117 := batch121 ++ branch116
theorem pass117 : branch117.all c.good = true :=
  Fast.Guard.merge c batch121 branch116 price121 pass116

def branch118 := branch115 ++ branch117
theorem pass118 : branch118.all c.good = true :=
  Fast.Guard.merge c branch115 branch117 pass115 pass117

def branch119 := branch114 ++ branch118
theorem pass119 : branch119.all c.good = true :=
  Fast.Guard.merge c branch114 branch118 pass114 pass118

def branch120 := branch111 ++ branch119
theorem pass120 : branch120.all c.good = true :=
  Fast.Guard.merge c branch111 branch119 pass111 pass119

def branch121 := batch124 ++ batch125
theorem pass121 : branch121.all c.good = true :=
  Fast.Guard.merge c batch124 batch125 price124 price125

def branch122 := batch126 ++ batch127
theorem pass122 : branch122.all c.good = true :=
  Fast.Guard.merge c batch126 batch127 price126 price127

def branch123 := branch121 ++ branch122
theorem pass123 : branch123.all c.good = true :=
  Fast.Guard.merge c branch121 branch122 pass121 pass122

def branch124 := batch128 ++ batch129
theorem pass124 : branch124.all c.good = true :=
  Fast.Guard.merge c batch128 batch129 price128 price129

def branch125 := batch131 ++ batch132
theorem pass125 : branch125.all c.good = true :=
  Fast.Guard.merge c batch131 batch132 price131 price132

def branch126 := batch130 ++ branch125
theorem pass126 : branch126.all c.good = true :=
  Fast.Guard.merge c batch130 branch125 price130 pass125

def branch127 := branch124 ++ branch126
theorem pass127 : branch127.all c.good = true :=
  Fast.Guard.merge c branch124 branch126 pass124 pass126

def branch128 := branch123 ++ branch127
theorem pass128 : branch128.all c.good = true :=
  Fast.Guard.merge c branch123 branch127 pass123 pass127

def branch129 := batch133 ++ batch134
theorem pass129 : branch129.all c.good = true :=
  Fast.Guard.merge c batch133 batch134 price133 price134

def branch130 := batch135 ++ batch136
theorem pass130 : branch130.all c.good = true :=
  Fast.Guard.merge c batch135 batch136 price135 price136

def branch131 := branch129 ++ branch130
theorem pass131 : branch131.all c.good = true :=
  Fast.Guard.merge c branch129 branch130 pass129 pass130

def branch132 := batch137 ++ batch138
theorem pass132 : branch132.all c.good = true :=
  Fast.Guard.merge c batch137 batch138 price137 price138

def branch133 := batch140 ++ batch141
theorem pass133 : branch133.all c.good = true :=
  Fast.Guard.merge c batch140 batch141 price140 price141

def branch134 := batch139 ++ branch133
theorem pass134 : branch134.all c.good = true :=
  Fast.Guard.merge c batch139 branch133 price139 pass133

def branch135 := branch132 ++ branch134
theorem pass135 : branch135.all c.good = true :=
  Fast.Guard.merge c branch132 branch134 pass132 pass134

def branch136 := branch131 ++ branch135
theorem pass136 : branch136.all c.good = true :=
  Fast.Guard.merge c branch131 branch135 pass131 pass135

def branch137 := branch128 ++ branch136
theorem pass137 : branch137.all c.good = true :=
  Fast.Guard.merge c branch128 branch136 pass128 pass136

def branch138 := branch120 ++ branch137
theorem pass138 : branch138.all c.good = true :=
  Fast.Guard.merge c branch120 branch137 pass120 pass137

def branch139 := branch103 ++ branch138
theorem pass139 : branch139.all c.good = true :=
  Fast.Guard.merge c branch103 branch138 pass103 pass138

def branch140 := branch69 ++ branch139
theorem pass140 : branch140.all c.good = true :=
  Fast.Guard.merge c branch69 branch139 pass69 pass139

def branch141 := batch142 ++ batch143
theorem pass141 : branch141.all c.good = true :=
  Fast.Guard.merge c batch142 batch143 price142 price143

def branch142 := batch144 ++ batch145
theorem pass142 : branch142.all c.good = true :=
  Fast.Guard.merge c batch144 batch145 price144 price145

def branch143 := branch141 ++ branch142
theorem pass143 : branch143.all c.good = true :=
  Fast.Guard.merge c branch141 branch142 pass141 pass142

def branch144 := batch146 ++ batch147
theorem pass144 : branch144.all c.good = true :=
  Fast.Guard.merge c batch146 batch147 price146 price147

def branch145 := batch148 ++ batch149
theorem pass145 : branch145.all c.good = true :=
  Fast.Guard.merge c batch148 batch149 price148 price149

def branch146 := branch144 ++ branch145
theorem pass146 : branch146.all c.good = true :=
  Fast.Guard.merge c branch144 branch145 pass144 pass145

def branch147 := branch143 ++ branch146
theorem pass147 : branch147.all c.good = true :=
  Fast.Guard.merge c branch143 branch146 pass143 pass146

def branch148 := batch150 ++ batch151
theorem pass148 : branch148.all c.good = true :=
  Fast.Guard.merge c batch150 batch151 price150 price151

def branch149 := batch152 ++ batch153
theorem pass149 : branch149.all c.good = true :=
  Fast.Guard.merge c batch152 batch153 price152 price153

def branch150 := branch148 ++ branch149
theorem pass150 : branch150.all c.good = true :=
  Fast.Guard.merge c branch148 branch149 pass148 pass149

def branch151 := batch154 ++ batch155
theorem pass151 : branch151.all c.good = true :=
  Fast.Guard.merge c batch154 batch155 price154 price155

def branch152 := batch157 ++ batch158
theorem pass152 : branch152.all c.good = true :=
  Fast.Guard.merge c batch157 batch158 price157 price158

def branch153 := batch156 ++ branch152
theorem pass153 : branch153.all c.good = true :=
  Fast.Guard.merge c batch156 branch152 price156 pass152

def branch154 := branch151 ++ branch153
theorem pass154 : branch154.all c.good = true :=
  Fast.Guard.merge c branch151 branch153 pass151 pass153

def branch155 := branch150 ++ branch154
theorem pass155 : branch155.all c.good = true :=
  Fast.Guard.merge c branch150 branch154 pass150 pass154

def branch156 := branch147 ++ branch155
theorem pass156 : branch156.all c.good = true :=
  Fast.Guard.merge c branch147 branch155 pass147 pass155

def branch157 := batch159 ++ batch160
theorem pass157 : branch157.all c.good = true :=
  Fast.Guard.merge c batch159 batch160 price159 price160

def branch158 := batch161 ++ batch162
theorem pass158 : branch158.all c.good = true :=
  Fast.Guard.merge c batch161 batch162 price161 price162

def branch159 := branch157 ++ branch158
theorem pass159 : branch159.all c.good = true :=
  Fast.Guard.merge c branch157 branch158 pass157 pass158

def branch160 := batch163 ++ batch164
theorem pass160 : branch160.all c.good = true :=
  Fast.Guard.merge c batch163 batch164 price163 price164

def branch161 := batch166 ++ batch167
theorem pass161 : branch161.all c.good = true :=
  Fast.Guard.merge c batch166 batch167 price166 price167

def branch162 := batch165 ++ branch161
theorem pass162 : branch162.all c.good = true :=
  Fast.Guard.merge c batch165 branch161 price165 pass161

def branch163 := branch160 ++ branch162
theorem pass163 : branch163.all c.good = true :=
  Fast.Guard.merge c branch160 branch162 pass160 pass162

def branch164 := branch159 ++ branch163
theorem pass164 : branch164.all c.good = true :=
  Fast.Guard.merge c branch159 branch163 pass159 pass163

def branch165 := batch168 ++ batch169
theorem pass165 : branch165.all c.good = true :=
  Fast.Guard.merge c batch168 batch169 price168 price169

def branch166 := batch170 ++ batch171
theorem pass166 : branch166.all c.good = true :=
  Fast.Guard.merge c batch170 batch171 price170 price171

def branch167 := branch165 ++ branch166
theorem pass167 : branch167.all c.good = true :=
  Fast.Guard.merge c branch165 branch166 pass165 pass166

def branch168 := batch172 ++ batch173
theorem pass168 : branch168.all c.good = true :=
  Fast.Guard.merge c batch172 batch173 price172 price173

def branch169 := batch175 ++ batch176
theorem pass169 : branch169.all c.good = true :=
  Fast.Guard.merge c batch175 batch176 price175 price176

def branch170 := batch174 ++ branch169
theorem pass170 : branch170.all c.good = true :=
  Fast.Guard.merge c batch174 branch169 price174 pass169

def branch171 := branch168 ++ branch170
theorem pass171 : branch171.all c.good = true :=
  Fast.Guard.merge c branch168 branch170 pass168 pass170

def branch172 := branch167 ++ branch171
theorem pass172 : branch172.all c.good = true :=
  Fast.Guard.merge c branch167 branch171 pass167 pass171

def branch173 := branch164 ++ branch172
theorem pass173 : branch173.all c.good = true :=
  Fast.Guard.merge c branch164 branch172 pass164 pass172

def branch174 := branch156 ++ branch173
theorem pass174 : branch174.all c.good = true :=
  Fast.Guard.merge c branch156 branch173 pass156 pass173

def branch175 := batch177 ++ batch178
theorem pass175 : branch175.all c.good = true :=
  Fast.Guard.merge c batch177 batch178 price177 price178

def branch176 := batch179 ++ batch180
theorem pass176 : branch176.all c.good = true :=
  Fast.Guard.merge c batch179 batch180 price179 price180

def branch177 := branch175 ++ branch176
theorem pass177 : branch177.all c.good = true :=
  Fast.Guard.merge c branch175 branch176 pass175 pass176

def branch178 := batch181 ++ batch182
theorem pass178 : branch178.all c.good = true :=
  Fast.Guard.merge c batch181 batch182 price181 price182

def branch179 := batch184 ++ batch185
theorem pass179 : branch179.all c.good = true :=
  Fast.Guard.merge c batch184 batch185 price184 price185

def branch180 := batch183 ++ branch179
theorem pass180 : branch180.all c.good = true :=
  Fast.Guard.merge c batch183 branch179 price183 pass179

def branch181 := branch178 ++ branch180
theorem pass181 : branch181.all c.good = true :=
  Fast.Guard.merge c branch178 branch180 pass178 pass180

def branch182 := branch177 ++ branch181
theorem pass182 : branch182.all c.good = true :=
  Fast.Guard.merge c branch177 branch181 pass177 pass181

def branch183 := batch186 ++ batch187
theorem pass183 : branch183.all c.good = true :=
  Fast.Guard.merge c batch186 batch187 price186 price187

def branch184 := batch188 ++ batch189
theorem pass184 : branch184.all c.good = true :=
  Fast.Guard.merge c batch188 batch189 price188 price189

def branch185 := branch183 ++ branch184
theorem pass185 : branch185.all c.good = true :=
  Fast.Guard.merge c branch183 branch184 pass183 pass184

def branch186 := batch190 ++ batch191
theorem pass186 : branch186.all c.good = true :=
  Fast.Guard.merge c batch190 batch191 price190 price191

def branch187 := batch193 ++ batch194
theorem pass187 : branch187.all c.good = true :=
  Fast.Guard.merge c batch193 batch194 price193 price194

def branch188 := batch192 ++ branch187
theorem pass188 : branch188.all c.good = true :=
  Fast.Guard.merge c batch192 branch187 price192 pass187

def branch189 := branch186 ++ branch188
theorem pass189 : branch189.all c.good = true :=
  Fast.Guard.merge c branch186 branch188 pass186 pass188

def branch190 := branch185 ++ branch189
theorem pass190 : branch190.all c.good = true :=
  Fast.Guard.merge c branch185 branch189 pass185 pass189

def branch191 := branch182 ++ branch190
theorem pass191 : branch191.all c.good = true :=
  Fast.Guard.merge c branch182 branch190 pass182 pass190

def branch192 := batch195 ++ batch196
theorem pass192 : branch192.all c.good = true :=
  Fast.Guard.merge c batch195 batch196 price195 price196

def branch193 := batch197 ++ batch198
theorem pass193 : branch193.all c.good = true :=
  Fast.Guard.merge c batch197 batch198 price197 price198

def branch194 := branch192 ++ branch193
theorem pass194 : branch194.all c.good = true :=
  Fast.Guard.merge c branch192 branch193 pass192 pass193

def branch195 := batch199 ++ batch200
theorem pass195 : branch195.all c.good = true :=
  Fast.Guard.merge c batch199 batch200 price199 price200

def branch196 := batch202 ++ batch203
theorem pass196 : branch196.all c.good = true :=
  Fast.Guard.merge c batch202 batch203 price202 price203

def branch197 := batch201 ++ branch196
theorem pass197 : branch197.all c.good = true :=
  Fast.Guard.merge c batch201 branch196 price201 pass196

def branch198 := branch195 ++ branch197
theorem pass198 : branch198.all c.good = true :=
  Fast.Guard.merge c branch195 branch197 pass195 pass197

def branch199 := branch194 ++ branch198
theorem pass199 : branch199.all c.good = true :=
  Fast.Guard.merge c branch194 branch198 pass194 pass198

def branch200 := batch204 ++ batch205
theorem pass200 : branch200.all c.good = true :=
  Fast.Guard.merge c batch204 batch205 price204 price205

def branch201 := batch206 ++ batch207
theorem pass201 : branch201.all c.good = true :=
  Fast.Guard.merge c batch206 batch207 price206 price207

def branch202 := branch200 ++ branch201
theorem pass202 : branch202.all c.good = true :=
  Fast.Guard.merge c branch200 branch201 pass200 pass201

def branch203 := batch208 ++ batch209
theorem pass203 : branch203.all c.good = true :=
  Fast.Guard.merge c batch208 batch209 price208 price209

def branch204 := batch211 ++ batch212
theorem pass204 : branch204.all c.good = true :=
  Fast.Guard.merge c batch211 batch212 price211 price212

def branch205 := batch210 ++ branch204
theorem pass205 : branch205.all c.good = true :=
  Fast.Guard.merge c batch210 branch204 price210 pass204

def branch206 := branch203 ++ branch205
theorem pass206 : branch206.all c.good = true :=
  Fast.Guard.merge c branch203 branch205 pass203 pass205

def branch207 := branch202 ++ branch206
theorem pass207 : branch207.all c.good = true :=
  Fast.Guard.merge c branch202 branch206 pass202 pass206

def branch208 := branch199 ++ branch207
theorem pass208 : branch208.all c.good = true :=
  Fast.Guard.merge c branch199 branch207 pass199 pass207

def branch209 := branch191 ++ branch208
theorem pass209 : branch209.all c.good = true :=
  Fast.Guard.merge c branch191 branch208 pass191 pass208

def branch210 := branch174 ++ branch209
theorem pass210 : branch210.all c.good = true :=
  Fast.Guard.merge c branch174 branch209 pass174 pass209

def branch211 := batch213 ++ batch214
theorem pass211 : branch211.all c.good = true :=
  Fast.Guard.merge c batch213 batch214 price213 price214

def branch212 := batch215 ++ batch216
theorem pass212 : branch212.all c.good = true :=
  Fast.Guard.merge c batch215 batch216 price215 price216

def branch213 := branch211 ++ branch212
theorem pass213 : branch213.all c.good = true :=
  Fast.Guard.merge c branch211 branch212 pass211 pass212

def branch214 := batch217 ++ batch218
theorem pass214 : branch214.all c.good = true :=
  Fast.Guard.merge c batch217 batch218 price217 price218

def branch215 := batch220 ++ batch221
theorem pass215 : branch215.all c.good = true :=
  Fast.Guard.merge c batch220 batch221 price220 price221

def branch216 := batch219 ++ branch215
theorem pass216 : branch216.all c.good = true :=
  Fast.Guard.merge c batch219 branch215 price219 pass215

def branch217 := branch214 ++ branch216
theorem pass217 : branch217.all c.good = true :=
  Fast.Guard.merge c branch214 branch216 pass214 pass216

def branch218 := branch213 ++ branch217
theorem pass218 : branch218.all c.good = true :=
  Fast.Guard.merge c branch213 branch217 pass213 pass217

def branch219 := batch222 ++ batch223
theorem pass219 : branch219.all c.good = true :=
  Fast.Guard.merge c batch222 batch223 price222 price223

def branch220 := batch224 ++ batch225
theorem pass220 : branch220.all c.good = true :=
  Fast.Guard.merge c batch224 batch225 price224 price225

def branch221 := branch219 ++ branch220
theorem pass221 : branch221.all c.good = true :=
  Fast.Guard.merge c branch219 branch220 pass219 pass220

def branch222 := batch226 ++ batch227
theorem pass222 : branch222.all c.good = true :=
  Fast.Guard.merge c batch226 batch227 price226 price227

def branch223 := batch229 ++ batch230
theorem pass223 : branch223.all c.good = true :=
  Fast.Guard.merge c batch229 batch230 price229 price230

def branch224 := batch228 ++ branch223
theorem pass224 : branch224.all c.good = true :=
  Fast.Guard.merge c batch228 branch223 price228 pass223

def branch225 := branch222 ++ branch224
theorem pass225 : branch225.all c.good = true :=
  Fast.Guard.merge c branch222 branch224 pass222 pass224

def branch226 := branch221 ++ branch225
theorem pass226 : branch226.all c.good = true :=
  Fast.Guard.merge c branch221 branch225 pass221 pass225

def branch227 := branch218 ++ branch226
theorem pass227 : branch227.all c.good = true :=
  Fast.Guard.merge c branch218 branch226 pass218 pass226

def branch228 := batch231 ++ batch232
theorem pass228 : branch228.all c.good = true :=
  Fast.Guard.merge c batch231 batch232 price231 price232

def branch229 := batch233 ++ batch234
theorem pass229 : branch229.all c.good = true :=
  Fast.Guard.merge c batch233 batch234 price233 price234

def branch230 := branch228 ++ branch229
theorem pass230 : branch230.all c.good = true :=
  Fast.Guard.merge c branch228 branch229 pass228 pass229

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

def branch235 := branch230 ++ branch234
theorem pass235 : branch235.all c.good = true :=
  Fast.Guard.merge c branch230 branch234 pass230 pass234

def branch236 := batch240 ++ batch241
theorem pass236 : branch236.all c.good = true :=
  Fast.Guard.merge c batch240 batch241 price240 price241

def branch237 := batch242 ++ batch243
theorem pass237 : branch237.all c.good = true :=
  Fast.Guard.merge c batch242 batch243 price242 price243

def branch238 := branch236 ++ branch237
theorem pass238 : branch238.all c.good = true :=
  Fast.Guard.merge c branch236 branch237 pass236 pass237

def branch239 := batch244 ++ batch245
theorem pass239 : branch239.all c.good = true :=
  Fast.Guard.merge c batch244 batch245 price244 price245

def branch240 := batch247 ++ batch248
theorem pass240 : branch240.all c.good = true :=
  Fast.Guard.merge c batch247 batch248 price247 price248

def branch241 := batch246 ++ branch240
theorem pass241 : branch241.all c.good = true :=
  Fast.Guard.merge c batch246 branch240 price246 pass240

def branch242 := branch239 ++ branch241
theorem pass242 : branch242.all c.good = true :=
  Fast.Guard.merge c branch239 branch241 pass239 pass241

def branch243 := branch238 ++ branch242
theorem pass243 : branch243.all c.good = true :=
  Fast.Guard.merge c branch238 branch242 pass238 pass242

def branch244 := branch235 ++ branch243
theorem pass244 : branch244.all c.good = true :=
  Fast.Guard.merge c branch235 branch243 pass235 pass243

def branch245 := branch227 ++ branch244
theorem pass245 : branch245.all c.good = true :=
  Fast.Guard.merge c branch227 branch244 pass227 pass244

def branch246 := batch249 ++ batch250
theorem pass246 : branch246.all c.good = true :=
  Fast.Guard.merge c batch249 batch250 price249 price250

def branch247 := batch251 ++ batch252
theorem pass247 : branch247.all c.good = true :=
  Fast.Guard.merge c batch251 batch252 price251 price252

def branch248 := branch246 ++ branch247
theorem pass248 : branch248.all c.good = true :=
  Fast.Guard.merge c branch246 branch247 pass246 pass247

def branch249 := batch253 ++ batch254
theorem pass249 : branch249.all c.good = true :=
  Fast.Guard.merge c batch253 batch254 price253 price254

def branch250 := batch256 ++ batch257
theorem pass250 : branch250.all c.good = true :=
  Fast.Guard.merge c batch256 batch257 price256 price257

def branch251 := batch255 ++ branch250
theorem pass251 : branch251.all c.good = true :=
  Fast.Guard.merge c batch255 branch250 price255 pass250

def branch252 := branch249 ++ branch251
theorem pass252 : branch252.all c.good = true :=
  Fast.Guard.merge c branch249 branch251 pass249 pass251

def branch253 := branch248 ++ branch252
theorem pass253 : branch253.all c.good = true :=
  Fast.Guard.merge c branch248 branch252 pass248 pass252

def branch254 := batch258 ++ batch259
theorem pass254 : branch254.all c.good = true :=
  Fast.Guard.merge c batch258 batch259 price258 price259

def branch255 := batch260 ++ batch261
theorem pass255 : branch255.all c.good = true :=
  Fast.Guard.merge c batch260 batch261 price260 price261

def branch256 := branch254 ++ branch255
theorem pass256 : branch256.all c.good = true :=
  Fast.Guard.merge c branch254 branch255 pass254 pass255

def branch257 := batch262 ++ batch263
theorem pass257 : branch257.all c.good = true :=
  Fast.Guard.merge c batch262 batch263 price262 price263

def branch258 := batch265 ++ batch266
theorem pass258 : branch258.all c.good = true :=
  Fast.Guard.merge c batch265 batch266 price265 price266

def branch259 := batch264 ++ branch258
theorem pass259 : branch259.all c.good = true :=
  Fast.Guard.merge c batch264 branch258 price264 pass258

def branch260 := branch257 ++ branch259
theorem pass260 : branch260.all c.good = true :=
  Fast.Guard.merge c branch257 branch259 pass257 pass259

def branch261 := branch256 ++ branch260
theorem pass261 : branch261.all c.good = true :=
  Fast.Guard.merge c branch256 branch260 pass256 pass260

def branch262 := branch253 ++ branch261
theorem pass262 : branch262.all c.good = true :=
  Fast.Guard.merge c branch253 branch261 pass253 pass261

def branch263 := batch267 ++ batch268
theorem pass263 : branch263.all c.good = true :=
  Fast.Guard.merge c batch267 batch268 price267 price268

def branch264 := batch269 ++ batch270
theorem pass264 : branch264.all c.good = true :=
  Fast.Guard.merge c batch269 batch270 price269 price270

def branch265 := branch263 ++ branch264
theorem pass265 : branch265.all c.good = true :=
  Fast.Guard.merge c branch263 branch264 pass263 pass264

def branch266 := batch271 ++ batch272
theorem pass266 : branch266.all c.good = true :=
  Fast.Guard.merge c batch271 batch272 price271 price272

def branch267 := batch274 ++ batch275
theorem pass267 : branch267.all c.good = true :=
  Fast.Guard.merge c batch274 batch275 price274 price275

def branch268 := batch273 ++ branch267
theorem pass268 : branch268.all c.good = true :=
  Fast.Guard.merge c batch273 branch267 price273 pass267

def branch269 := branch266 ++ branch268
theorem pass269 : branch269.all c.good = true :=
  Fast.Guard.merge c branch266 branch268 pass266 pass268

def branch270 := branch265 ++ branch269
theorem pass270 : branch270.all c.good = true :=
  Fast.Guard.merge c branch265 branch269 pass265 pass269

def branch271 := batch276 ++ batch277
theorem pass271 : branch271.all c.good = true :=
  Fast.Guard.merge c batch276 batch277 price276 price277

def branch272 := batch278 ++ batch279
theorem pass272 : branch272.all c.good = true :=
  Fast.Guard.merge c batch278 batch279 price278 price279

def branch273 := branch271 ++ branch272
theorem pass273 : branch273.all c.good = true :=
  Fast.Guard.merge c branch271 branch272 pass271 pass272

def branch274 := batch280 ++ batch281
theorem pass274 : branch274.all c.good = true :=
  Fast.Guard.merge c batch280 batch281 price280 price281

def branch275 := batch283 ++ batch284
theorem pass275 : branch275.all c.good = true :=
  Fast.Guard.merge c batch283 batch284 price283 price284

def branch276 := batch282 ++ branch275
theorem pass276 : branch276.all c.good = true :=
  Fast.Guard.merge c batch282 branch275 price282 pass275

def branch277 := branch274 ++ branch276
theorem pass277 : branch277.all c.good = true :=
  Fast.Guard.merge c branch274 branch276 pass274 pass276

def branch278 := branch273 ++ branch277
theorem pass278 : branch278.all c.good = true :=
  Fast.Guard.merge c branch273 branch277 pass273 pass277

def branch279 := branch270 ++ branch278
theorem pass279 : branch279.all c.good = true :=
  Fast.Guard.merge c branch270 branch278 pass270 pass278

def branch280 := branch262 ++ branch279
theorem pass280 : branch280.all c.good = true :=
  Fast.Guard.merge c branch262 branch279 pass262 pass279

def branch281 := branch245 ++ branch280
theorem pass281 : branch281.all c.good = true :=
  Fast.Guard.merge c branch245 branch280 pass245 pass280

def branch282 := branch210 ++ branch281
theorem pass282 : branch282.all c.good = true :=
  Fast.Guard.merge c branch210 branch281 pass210 pass281

def branch283 := branch140 ++ branch282
theorem pass283 : branch283.all c.good = true :=
  Fast.Guard.merge c branch140 branch282 pass140 pass282

def stream := branch283
theorem prices : stream.all c.good = true := pass283
theorem boxes : V34Batch.fast stream [V34Batch.initial] = true := by decide +kernel
theorem accepted : c.accepted stream = true := Fast.Guard.pass boxes prices
end T17.PilotE17
