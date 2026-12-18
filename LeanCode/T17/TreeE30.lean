import T17.TreeE30Rate000
import T17.TreeE30Rate001
import T17.TreeE30Rate002
import T17.TreeE30Rate003
import T17.TreeE30Rate004
import T17.TreeE30Rate005
import T17.TreeE30Rate006
import T17.TreeE30Rate007
import T17.TreeE30Rate008
import T17.TreeE30Rate009
import T17.TreeE30Rate010

namespace T17.PilotE30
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

def branch134 := batch139 ++ batch140
theorem pass134 : branch134.all c.good = true :=
  Fast.Guard.merge c batch139 batch140 price139 price140

def branch135 := batch138 ++ branch134
theorem pass135 : branch135.all c.good = true :=
  Fast.Guard.merge c batch138 branch134 price138 pass134

def branch136 := batch142 ++ batch143
theorem pass136 : branch136.all c.good = true :=
  Fast.Guard.merge c batch142 batch143 price142 price143

def branch137 := batch141 ++ branch136
theorem pass137 : branch137.all c.good = true :=
  Fast.Guard.merge c batch141 branch136 price141 pass136

def branch138 := branch135 ++ branch137
theorem pass138 : branch138.all c.good = true :=
  Fast.Guard.merge c branch135 branch137 pass135 pass137

def branch139 := branch133 ++ branch138
theorem pass139 : branch139.all c.good = true :=
  Fast.Guard.merge c branch133 branch138 pass133 pass138

def branch140 := branch129 ++ branch139
theorem pass140 : branch140.all c.good = true :=
  Fast.Guard.merge c branch129 branch139 pass129 pass139

def branch141 := batch144 ++ batch145
theorem pass141 : branch141.all c.good = true :=
  Fast.Guard.merge c batch144 batch145 price144 price145

def branch142 := batch147 ++ batch148
theorem pass142 : branch142.all c.good = true :=
  Fast.Guard.merge c batch147 batch148 price147 price148

def branch143 := batch146 ++ branch142
theorem pass143 : branch143.all c.good = true :=
  Fast.Guard.merge c batch146 branch142 price146 pass142

def branch144 := branch141 ++ branch143
theorem pass144 : branch144.all c.good = true :=
  Fast.Guard.merge c branch141 branch143 pass141 pass143

def branch145 := batch149 ++ batch150
theorem pass145 : branch145.all c.good = true :=
  Fast.Guard.merge c batch149 batch150 price149 price150

def branch146 := batch152 ++ batch153
theorem pass146 : branch146.all c.good = true :=
  Fast.Guard.merge c batch152 batch153 price152 price153

def branch147 := batch151 ++ branch146
theorem pass147 : branch147.all c.good = true :=
  Fast.Guard.merge c batch151 branch146 price151 pass146

def branch148 := branch145 ++ branch147
theorem pass148 : branch148.all c.good = true :=
  Fast.Guard.merge c branch145 branch147 pass145 pass147

def branch149 := branch144 ++ branch148
theorem pass149 : branch149.all c.good = true :=
  Fast.Guard.merge c branch144 branch148 pass144 pass148

def branch150 := batch154 ++ batch155
theorem pass150 : branch150.all c.good = true :=
  Fast.Guard.merge c batch154 batch155 price154 price155

def branch151 := batch157 ++ batch158
theorem pass151 : branch151.all c.good = true :=
  Fast.Guard.merge c batch157 batch158 price157 price158

def branch152 := batch156 ++ branch151
theorem pass152 : branch152.all c.good = true :=
  Fast.Guard.merge c batch156 branch151 price156 pass151

def branch153 := branch150 ++ branch152
theorem pass153 : branch153.all c.good = true :=
  Fast.Guard.merge c branch150 branch152 pass150 pass152

def branch154 := batch160 ++ batch161
theorem pass154 : branch154.all c.good = true :=
  Fast.Guard.merge c batch160 batch161 price160 price161

def branch155 := batch159 ++ branch154
theorem pass155 : branch155.all c.good = true :=
  Fast.Guard.merge c batch159 branch154 price159 pass154

def branch156 := batch163 ++ batch164
theorem pass156 : branch156.all c.good = true :=
  Fast.Guard.merge c batch163 batch164 price163 price164

def branch157 := batch162 ++ branch156
theorem pass157 : branch157.all c.good = true :=
  Fast.Guard.merge c batch162 branch156 price162 pass156

def branch158 := branch155 ++ branch157
theorem pass158 : branch158.all c.good = true :=
  Fast.Guard.merge c branch155 branch157 pass155 pass157

def branch159 := branch153 ++ branch158
theorem pass159 : branch159.all c.good = true :=
  Fast.Guard.merge c branch153 branch158 pass153 pass158

def branch160 := branch149 ++ branch159
theorem pass160 : branch160.all c.good = true :=
  Fast.Guard.merge c branch149 branch159 pass149 pass159

def branch161 := branch140 ++ branch160
theorem pass161 : branch161.all c.good = true :=
  Fast.Guard.merge c branch140 branch160 pass140 pass160

def branch162 := branch120 ++ branch161
theorem pass162 : branch162.all c.good = true :=
  Fast.Guard.merge c branch120 branch161 pass120 pass161

def branch163 := branch80 ++ branch162
theorem pass163 : branch163.all c.good = true :=
  Fast.Guard.merge c branch80 branch162 pass80 pass162

def stream := branch163
theorem prices : stream.all c.good = true := pass163
theorem boxes : V34Batch.fast stream [V34Batch.initial] = true := by decide +kernel
theorem accepted : c.accepted stream = true := Fast.Guard.pass boxes prices
end T17.PilotE30
