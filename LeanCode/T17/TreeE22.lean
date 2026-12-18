import T17.TreeE22Rate000
import T17.TreeE22Rate001
import T17.TreeE22Rate002
import T17.TreeE22Rate003
import T17.TreeE22Rate004
import T17.TreeE22Rate005
import T17.TreeE22Rate006
import T17.TreeE22Rate007
import T17.TreeE22Rate008
import T17.TreeE22Rate009
import T17.TreeE22Rate010
import T17.TreeE22Rate011
import T17.TreeE22Rate012
import T17.TreeE22Rate013
import T17.TreeE22Rate014
import T17.TreeE22Rate015
import T17.TreeE22Rate016
import T17.TreeE22Rate017

namespace T17.PilotE22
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

def branch38 := batch41 ++ batch42
theorem pass38 : branch38.all c.good = true :=
  Fast.Guard.merge c batch41 batch42 price41 price42

def branch39 := branch37 ++ branch38
theorem pass39 : branch39.all c.good = true :=
  Fast.Guard.merge c branch37 branch38 pass37 pass38

def branch40 := branch36 ++ branch39
theorem pass40 : branch40.all c.good = true :=
  Fast.Guard.merge c branch36 branch39 pass36 pass39

def branch41 := batch43 ++ batch44
theorem pass41 : branch41.all c.good = true :=
  Fast.Guard.merge c batch43 batch44 price43 price44

def branch42 := batch45 ++ batch46
theorem pass42 : branch42.all c.good = true :=
  Fast.Guard.merge c batch45 batch46 price45 price46

def branch43 := branch41 ++ branch42
theorem pass43 : branch43.all c.good = true :=
  Fast.Guard.merge c branch41 branch42 pass41 pass42

def branch44 := batch47 ++ batch48
theorem pass44 : branch44.all c.good = true :=
  Fast.Guard.merge c batch47 batch48 price47 price48

def branch45 := batch50 ++ batch51
theorem pass45 : branch45.all c.good = true :=
  Fast.Guard.merge c batch50 batch51 price50 price51

def branch46 := batch49 ++ branch45
theorem pass46 : branch46.all c.good = true :=
  Fast.Guard.merge c batch49 branch45 price49 pass45

def branch47 := branch44 ++ branch46
theorem pass47 : branch47.all c.good = true :=
  Fast.Guard.merge c branch44 branch46 pass44 pass46

def branch48 := branch43 ++ branch47
theorem pass48 : branch48.all c.good = true :=
  Fast.Guard.merge c branch43 branch47 pass43 pass47

def branch49 := branch40 ++ branch48
theorem pass49 : branch49.all c.good = true :=
  Fast.Guard.merge c branch40 branch48 pass40 pass48

def branch50 := batch52 ++ batch53
theorem pass50 : branch50.all c.good = true :=
  Fast.Guard.merge c batch52 batch53 price52 price53

def branch51 := batch54 ++ batch55
theorem pass51 : branch51.all c.good = true :=
  Fast.Guard.merge c batch54 batch55 price54 price55

def branch52 := branch50 ++ branch51
theorem pass52 : branch52.all c.good = true :=
  Fast.Guard.merge c branch50 branch51 pass50 pass51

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

def branch58 := batch61 ++ batch62
theorem pass58 : branch58.all c.good = true :=
  Fast.Guard.merge c batch61 batch62 price61 price62

def branch59 := batch63 ++ batch64
theorem pass59 : branch59.all c.good = true :=
  Fast.Guard.merge c batch63 batch64 price63 price64

def branch60 := branch58 ++ branch59
theorem pass60 : branch60.all c.good = true :=
  Fast.Guard.merge c branch58 branch59 pass58 pass59

def branch61 := batch65 ++ batch66
theorem pass61 : branch61.all c.good = true :=
  Fast.Guard.merge c batch65 batch66 price65 price66

def branch62 := batch68 ++ batch69
theorem pass62 : branch62.all c.good = true :=
  Fast.Guard.merge c batch68 batch69 price68 price69

def branch63 := batch67 ++ branch62
theorem pass63 : branch63.all c.good = true :=
  Fast.Guard.merge c batch67 branch62 price67 pass62

def branch64 := branch61 ++ branch63
theorem pass64 : branch64.all c.good = true :=
  Fast.Guard.merge c branch61 branch63 pass61 pass63

def branch65 := branch60 ++ branch64
theorem pass65 : branch65.all c.good = true :=
  Fast.Guard.merge c branch60 branch64 pass60 pass64

def branch66 := branch57 ++ branch65
theorem pass66 : branch66.all c.good = true :=
  Fast.Guard.merge c branch57 branch65 pass57 pass65

def branch67 := branch49 ++ branch66
theorem pass67 : branch67.all c.good = true :=
  Fast.Guard.merge c branch49 branch66 pass49 pass66

def branch68 := branch33 ++ branch67
theorem pass68 : branch68.all c.good = true :=
  Fast.Guard.merge c branch33 branch67 pass33 pass67

def branch69 := batch70 ++ batch71
theorem pass69 : branch69.all c.good = true :=
  Fast.Guard.merge c batch70 batch71 price70 price71

def branch70 := batch72 ++ batch73
theorem pass70 : branch70.all c.good = true :=
  Fast.Guard.merge c batch72 batch73 price72 price73

def branch71 := branch69 ++ branch70
theorem pass71 : branch71.all c.good = true :=
  Fast.Guard.merge c branch69 branch70 pass69 pass70

def branch72 := batch74 ++ batch75
theorem pass72 : branch72.all c.good = true :=
  Fast.Guard.merge c batch74 batch75 price74 price75

def branch73 := batch76 ++ batch77
theorem pass73 : branch73.all c.good = true :=
  Fast.Guard.merge c batch76 batch77 price76 price77

def branch74 := branch72 ++ branch73
theorem pass74 : branch74.all c.good = true :=
  Fast.Guard.merge c branch72 branch73 pass72 pass73

def branch75 := branch71 ++ branch74
theorem pass75 : branch75.all c.good = true :=
  Fast.Guard.merge c branch71 branch74 pass71 pass74

def branch76 := batch78 ++ batch79
theorem pass76 : branch76.all c.good = true :=
  Fast.Guard.merge c batch78 batch79 price78 price79

def branch77 := batch80 ++ batch81
theorem pass77 : branch77.all c.good = true :=
  Fast.Guard.merge c batch80 batch81 price80 price81

def branch78 := branch76 ++ branch77
theorem pass78 : branch78.all c.good = true :=
  Fast.Guard.merge c branch76 branch77 pass76 pass77

def branch79 := batch82 ++ batch83
theorem pass79 : branch79.all c.good = true :=
  Fast.Guard.merge c batch82 batch83 price82 price83

def branch80 := batch85 ++ batch86
theorem pass80 : branch80.all c.good = true :=
  Fast.Guard.merge c batch85 batch86 price85 price86

def branch81 := batch84 ++ branch80
theorem pass81 : branch81.all c.good = true :=
  Fast.Guard.merge c batch84 branch80 price84 pass80

def branch82 := branch79 ++ branch81
theorem pass82 : branch82.all c.good = true :=
  Fast.Guard.merge c branch79 branch81 pass79 pass81

def branch83 := branch78 ++ branch82
theorem pass83 : branch83.all c.good = true :=
  Fast.Guard.merge c branch78 branch82 pass78 pass82

def branch84 := branch75 ++ branch83
theorem pass84 : branch84.all c.good = true :=
  Fast.Guard.merge c branch75 branch83 pass75 pass83

def branch85 := batch87 ++ batch88
theorem pass85 : branch85.all c.good = true :=
  Fast.Guard.merge c batch87 batch88 price87 price88

def branch86 := batch89 ++ batch90
theorem pass86 : branch86.all c.good = true :=
  Fast.Guard.merge c batch89 batch90 price89 price90

def branch87 := branch85 ++ branch86
theorem pass87 : branch87.all c.good = true :=
  Fast.Guard.merge c branch85 branch86 pass85 pass86

def branch88 := batch91 ++ batch92
theorem pass88 : branch88.all c.good = true :=
  Fast.Guard.merge c batch91 batch92 price91 price92

def branch89 := batch94 ++ batch95
theorem pass89 : branch89.all c.good = true :=
  Fast.Guard.merge c batch94 batch95 price94 price95

def branch90 := batch93 ++ branch89
theorem pass90 : branch90.all c.good = true :=
  Fast.Guard.merge c batch93 branch89 price93 pass89

def branch91 := branch88 ++ branch90
theorem pass91 : branch91.all c.good = true :=
  Fast.Guard.merge c branch88 branch90 pass88 pass90

def branch92 := branch87 ++ branch91
theorem pass92 : branch92.all c.good = true :=
  Fast.Guard.merge c branch87 branch91 pass87 pass91

def branch93 := batch96 ++ batch97
theorem pass93 : branch93.all c.good = true :=
  Fast.Guard.merge c batch96 batch97 price96 price97

def branch94 := batch98 ++ batch99
theorem pass94 : branch94.all c.good = true :=
  Fast.Guard.merge c batch98 batch99 price98 price99

def branch95 := branch93 ++ branch94
theorem pass95 : branch95.all c.good = true :=
  Fast.Guard.merge c branch93 branch94 pass93 pass94

def branch96 := batch100 ++ batch101
theorem pass96 : branch96.all c.good = true :=
  Fast.Guard.merge c batch100 batch101 price100 price101

def branch97 := batch103 ++ batch104
theorem pass97 : branch97.all c.good = true :=
  Fast.Guard.merge c batch103 batch104 price103 price104

def branch98 := batch102 ++ branch97
theorem pass98 : branch98.all c.good = true :=
  Fast.Guard.merge c batch102 branch97 price102 pass97

def branch99 := branch96 ++ branch98
theorem pass99 : branch99.all c.good = true :=
  Fast.Guard.merge c branch96 branch98 pass96 pass98

def branch100 := branch95 ++ branch99
theorem pass100 : branch100.all c.good = true :=
  Fast.Guard.merge c branch95 branch99 pass95 pass99

def branch101 := branch92 ++ branch100
theorem pass101 : branch101.all c.good = true :=
  Fast.Guard.merge c branch92 branch100 pass92 pass100

def branch102 := branch84 ++ branch101
theorem pass102 : branch102.all c.good = true :=
  Fast.Guard.merge c branch84 branch101 pass84 pass101

def branch103 := batch105 ++ batch106
theorem pass103 : branch103.all c.good = true :=
  Fast.Guard.merge c batch105 batch106 price105 price106

def branch104 := batch107 ++ batch108
theorem pass104 : branch104.all c.good = true :=
  Fast.Guard.merge c batch107 batch108 price107 price108

def branch105 := branch103 ++ branch104
theorem pass105 : branch105.all c.good = true :=
  Fast.Guard.merge c branch103 branch104 pass103 pass104

def branch106 := batch109 ++ batch110
theorem pass106 : branch106.all c.good = true :=
  Fast.Guard.merge c batch109 batch110 price109 price110

def branch107 := batch111 ++ batch112
theorem pass107 : branch107.all c.good = true :=
  Fast.Guard.merge c batch111 batch112 price111 price112

def branch108 := branch106 ++ branch107
theorem pass108 : branch108.all c.good = true :=
  Fast.Guard.merge c branch106 branch107 pass106 pass107

def branch109 := branch105 ++ branch108
theorem pass109 : branch109.all c.good = true :=
  Fast.Guard.merge c branch105 branch108 pass105 pass108

def branch110 := batch113 ++ batch114
theorem pass110 : branch110.all c.good = true :=
  Fast.Guard.merge c batch113 batch114 price113 price114

def branch111 := batch115 ++ batch116
theorem pass111 : branch111.all c.good = true :=
  Fast.Guard.merge c batch115 batch116 price115 price116

def branch112 := branch110 ++ branch111
theorem pass112 : branch112.all c.good = true :=
  Fast.Guard.merge c branch110 branch111 pass110 pass111

def branch113 := batch117 ++ batch118
theorem pass113 : branch113.all c.good = true :=
  Fast.Guard.merge c batch117 batch118 price117 price118

def branch114 := batch120 ++ batch121
theorem pass114 : branch114.all c.good = true :=
  Fast.Guard.merge c batch120 batch121 price120 price121

def branch115 := batch119 ++ branch114
theorem pass115 : branch115.all c.good = true :=
  Fast.Guard.merge c batch119 branch114 price119 pass114

def branch116 := branch113 ++ branch115
theorem pass116 : branch116.all c.good = true :=
  Fast.Guard.merge c branch113 branch115 pass113 pass115

def branch117 := branch112 ++ branch116
theorem pass117 : branch117.all c.good = true :=
  Fast.Guard.merge c branch112 branch116 pass112 pass116

def branch118 := branch109 ++ branch117
theorem pass118 : branch118.all c.good = true :=
  Fast.Guard.merge c branch109 branch117 pass109 pass117

def branch119 := batch122 ++ batch123
theorem pass119 : branch119.all c.good = true :=
  Fast.Guard.merge c batch122 batch123 price122 price123

def branch120 := batch124 ++ batch125
theorem pass120 : branch120.all c.good = true :=
  Fast.Guard.merge c batch124 batch125 price124 price125

def branch121 := branch119 ++ branch120
theorem pass121 : branch121.all c.good = true :=
  Fast.Guard.merge c branch119 branch120 pass119 pass120

def branch122 := batch126 ++ batch127
theorem pass122 : branch122.all c.good = true :=
  Fast.Guard.merge c batch126 batch127 price126 price127

def branch123 := batch129 ++ batch130
theorem pass123 : branch123.all c.good = true :=
  Fast.Guard.merge c batch129 batch130 price129 price130

def branch124 := batch128 ++ branch123
theorem pass124 : branch124.all c.good = true :=
  Fast.Guard.merge c batch128 branch123 price128 pass123

def branch125 := branch122 ++ branch124
theorem pass125 : branch125.all c.good = true :=
  Fast.Guard.merge c branch122 branch124 pass122 pass124

def branch126 := branch121 ++ branch125
theorem pass126 : branch126.all c.good = true :=
  Fast.Guard.merge c branch121 branch125 pass121 pass125

def branch127 := batch131 ++ batch132
theorem pass127 : branch127.all c.good = true :=
  Fast.Guard.merge c batch131 batch132 price131 price132

def branch128 := batch133 ++ batch134
theorem pass128 : branch128.all c.good = true :=
  Fast.Guard.merge c batch133 batch134 price133 price134

def branch129 := branch127 ++ branch128
theorem pass129 : branch129.all c.good = true :=
  Fast.Guard.merge c branch127 branch128 pass127 pass128

def branch130 := batch135 ++ batch136
theorem pass130 : branch130.all c.good = true :=
  Fast.Guard.merge c batch135 batch136 price135 price136

def branch131 := batch138 ++ batch139
theorem pass131 : branch131.all c.good = true :=
  Fast.Guard.merge c batch138 batch139 price138 price139

def branch132 := batch137 ++ branch131
theorem pass132 : branch132.all c.good = true :=
  Fast.Guard.merge c batch137 branch131 price137 pass131

def branch133 := branch130 ++ branch132
theorem pass133 : branch133.all c.good = true :=
  Fast.Guard.merge c branch130 branch132 pass130 pass132

def branch134 := branch129 ++ branch133
theorem pass134 : branch134.all c.good = true :=
  Fast.Guard.merge c branch129 branch133 pass129 pass133

def branch135 := branch126 ++ branch134
theorem pass135 : branch135.all c.good = true :=
  Fast.Guard.merge c branch126 branch134 pass126 pass134

def branch136 := branch118 ++ branch135
theorem pass136 : branch136.all c.good = true :=
  Fast.Guard.merge c branch118 branch135 pass118 pass135

def branch137 := branch102 ++ branch136
theorem pass137 : branch137.all c.good = true :=
  Fast.Guard.merge c branch102 branch136 pass102 pass136

def branch138 := branch68 ++ branch137
theorem pass138 : branch138.all c.good = true :=
  Fast.Guard.merge c branch68 branch137 pass68 pass137

def branch139 := batch140 ++ batch141
theorem pass139 : branch139.all c.good = true :=
  Fast.Guard.merge c batch140 batch141 price140 price141

def branch140 := batch142 ++ batch143
theorem pass140 : branch140.all c.good = true :=
  Fast.Guard.merge c batch142 batch143 price142 price143

def branch141 := branch139 ++ branch140
theorem pass141 : branch141.all c.good = true :=
  Fast.Guard.merge c branch139 branch140 pass139 pass140

def branch142 := batch144 ++ batch145
theorem pass142 : branch142.all c.good = true :=
  Fast.Guard.merge c batch144 batch145 price144 price145

def branch143 := batch146 ++ batch147
theorem pass143 : branch143.all c.good = true :=
  Fast.Guard.merge c batch146 batch147 price146 price147

def branch144 := branch142 ++ branch143
theorem pass144 : branch144.all c.good = true :=
  Fast.Guard.merge c branch142 branch143 pass142 pass143

def branch145 := branch141 ++ branch144
theorem pass145 : branch145.all c.good = true :=
  Fast.Guard.merge c branch141 branch144 pass141 pass144

def branch146 := batch148 ++ batch149
theorem pass146 : branch146.all c.good = true :=
  Fast.Guard.merge c batch148 batch149 price148 price149

def branch147 := batch150 ++ batch151
theorem pass147 : branch147.all c.good = true :=
  Fast.Guard.merge c batch150 batch151 price150 price151

def branch148 := branch146 ++ branch147
theorem pass148 : branch148.all c.good = true :=
  Fast.Guard.merge c branch146 branch147 pass146 pass147

def branch149 := batch152 ++ batch153
theorem pass149 : branch149.all c.good = true :=
  Fast.Guard.merge c batch152 batch153 price152 price153

def branch150 := batch155 ++ batch156
theorem pass150 : branch150.all c.good = true :=
  Fast.Guard.merge c batch155 batch156 price155 price156

def branch151 := batch154 ++ branch150
theorem pass151 : branch151.all c.good = true :=
  Fast.Guard.merge c batch154 branch150 price154 pass150

def branch152 := branch149 ++ branch151
theorem pass152 : branch152.all c.good = true :=
  Fast.Guard.merge c branch149 branch151 pass149 pass151

def branch153 := branch148 ++ branch152
theorem pass153 : branch153.all c.good = true :=
  Fast.Guard.merge c branch148 branch152 pass148 pass152

def branch154 := branch145 ++ branch153
theorem pass154 : branch154.all c.good = true :=
  Fast.Guard.merge c branch145 branch153 pass145 pass153

def branch155 := batch157 ++ batch158
theorem pass155 : branch155.all c.good = true :=
  Fast.Guard.merge c batch157 batch158 price157 price158

def branch156 := batch159 ++ batch160
theorem pass156 : branch156.all c.good = true :=
  Fast.Guard.merge c batch159 batch160 price159 price160

def branch157 := branch155 ++ branch156
theorem pass157 : branch157.all c.good = true :=
  Fast.Guard.merge c branch155 branch156 pass155 pass156

def branch158 := batch161 ++ batch162
theorem pass158 : branch158.all c.good = true :=
  Fast.Guard.merge c batch161 batch162 price161 price162

def branch159 := batch164 ++ batch165
theorem pass159 : branch159.all c.good = true :=
  Fast.Guard.merge c batch164 batch165 price164 price165

def branch160 := batch163 ++ branch159
theorem pass160 : branch160.all c.good = true :=
  Fast.Guard.merge c batch163 branch159 price163 pass159

def branch161 := branch158 ++ branch160
theorem pass161 : branch161.all c.good = true :=
  Fast.Guard.merge c branch158 branch160 pass158 pass160

def branch162 := branch157 ++ branch161
theorem pass162 : branch162.all c.good = true :=
  Fast.Guard.merge c branch157 branch161 pass157 pass161

def branch163 := batch166 ++ batch167
theorem pass163 : branch163.all c.good = true :=
  Fast.Guard.merge c batch166 batch167 price166 price167

def branch164 := batch168 ++ batch169
theorem pass164 : branch164.all c.good = true :=
  Fast.Guard.merge c batch168 batch169 price168 price169

def branch165 := branch163 ++ branch164
theorem pass165 : branch165.all c.good = true :=
  Fast.Guard.merge c branch163 branch164 pass163 pass164

def branch166 := batch170 ++ batch171
theorem pass166 : branch166.all c.good = true :=
  Fast.Guard.merge c batch170 batch171 price170 price171

def branch167 := batch173 ++ batch174
theorem pass167 : branch167.all c.good = true :=
  Fast.Guard.merge c batch173 batch174 price173 price174

def branch168 := batch172 ++ branch167
theorem pass168 : branch168.all c.good = true :=
  Fast.Guard.merge c batch172 branch167 price172 pass167

def branch169 := branch166 ++ branch168
theorem pass169 : branch169.all c.good = true :=
  Fast.Guard.merge c branch166 branch168 pass166 pass168

def branch170 := branch165 ++ branch169
theorem pass170 : branch170.all c.good = true :=
  Fast.Guard.merge c branch165 branch169 pass165 pass169

def branch171 := branch162 ++ branch170
theorem pass171 : branch171.all c.good = true :=
  Fast.Guard.merge c branch162 branch170 pass162 pass170

def branch172 := branch154 ++ branch171
theorem pass172 : branch172.all c.good = true :=
  Fast.Guard.merge c branch154 branch171 pass154 pass171

def branch173 := batch175 ++ batch176
theorem pass173 : branch173.all c.good = true :=
  Fast.Guard.merge c batch175 batch176 price175 price176

def branch174 := batch177 ++ batch178
theorem pass174 : branch174.all c.good = true :=
  Fast.Guard.merge c batch177 batch178 price177 price178

def branch175 := branch173 ++ branch174
theorem pass175 : branch175.all c.good = true :=
  Fast.Guard.merge c branch173 branch174 pass173 pass174

def branch176 := batch179 ++ batch180
theorem pass176 : branch176.all c.good = true :=
  Fast.Guard.merge c batch179 batch180 price179 price180

def branch177 := batch181 ++ batch182
theorem pass177 : branch177.all c.good = true :=
  Fast.Guard.merge c batch181 batch182 price181 price182

def branch178 := branch176 ++ branch177
theorem pass178 : branch178.all c.good = true :=
  Fast.Guard.merge c branch176 branch177 pass176 pass177

def branch179 := branch175 ++ branch178
theorem pass179 : branch179.all c.good = true :=
  Fast.Guard.merge c branch175 branch178 pass175 pass178

def branch180 := batch183 ++ batch184
theorem pass180 : branch180.all c.good = true :=
  Fast.Guard.merge c batch183 batch184 price183 price184

def branch181 := batch185 ++ batch186
theorem pass181 : branch181.all c.good = true :=
  Fast.Guard.merge c batch185 batch186 price185 price186

def branch182 := branch180 ++ branch181
theorem pass182 : branch182.all c.good = true :=
  Fast.Guard.merge c branch180 branch181 pass180 pass181

def branch183 := batch187 ++ batch188
theorem pass183 : branch183.all c.good = true :=
  Fast.Guard.merge c batch187 batch188 price187 price188

def branch184 := batch190 ++ batch191
theorem pass184 : branch184.all c.good = true :=
  Fast.Guard.merge c batch190 batch191 price190 price191

def branch185 := batch189 ++ branch184
theorem pass185 : branch185.all c.good = true :=
  Fast.Guard.merge c batch189 branch184 price189 pass184

def branch186 := branch183 ++ branch185
theorem pass186 : branch186.all c.good = true :=
  Fast.Guard.merge c branch183 branch185 pass183 pass185

def branch187 := branch182 ++ branch186
theorem pass187 : branch187.all c.good = true :=
  Fast.Guard.merge c branch182 branch186 pass182 pass186

def branch188 := branch179 ++ branch187
theorem pass188 : branch188.all c.good = true :=
  Fast.Guard.merge c branch179 branch187 pass179 pass187

def branch189 := batch192 ++ batch193
theorem pass189 : branch189.all c.good = true :=
  Fast.Guard.merge c batch192 batch193 price192 price193

def branch190 := batch194 ++ batch195
theorem pass190 : branch190.all c.good = true :=
  Fast.Guard.merge c batch194 batch195 price194 price195

def branch191 := branch189 ++ branch190
theorem pass191 : branch191.all c.good = true :=
  Fast.Guard.merge c branch189 branch190 pass189 pass190

def branch192 := batch196 ++ batch197
theorem pass192 : branch192.all c.good = true :=
  Fast.Guard.merge c batch196 batch197 price196 price197

def branch193 := batch199 ++ batch200
theorem pass193 : branch193.all c.good = true :=
  Fast.Guard.merge c batch199 batch200 price199 price200

def branch194 := batch198 ++ branch193
theorem pass194 : branch194.all c.good = true :=
  Fast.Guard.merge c batch198 branch193 price198 pass193

def branch195 := branch192 ++ branch194
theorem pass195 : branch195.all c.good = true :=
  Fast.Guard.merge c branch192 branch194 pass192 pass194

def branch196 := branch191 ++ branch195
theorem pass196 : branch196.all c.good = true :=
  Fast.Guard.merge c branch191 branch195 pass191 pass195

def branch197 := batch201 ++ batch202
theorem pass197 : branch197.all c.good = true :=
  Fast.Guard.merge c batch201 batch202 price201 price202

def branch198 := batch203 ++ batch204
theorem pass198 : branch198.all c.good = true :=
  Fast.Guard.merge c batch203 batch204 price203 price204

def branch199 := branch197 ++ branch198
theorem pass199 : branch199.all c.good = true :=
  Fast.Guard.merge c branch197 branch198 pass197 pass198

def branch200 := batch205 ++ batch206
theorem pass200 : branch200.all c.good = true :=
  Fast.Guard.merge c batch205 batch206 price205 price206

def branch201 := batch208 ++ batch209
theorem pass201 : branch201.all c.good = true :=
  Fast.Guard.merge c batch208 batch209 price208 price209

def branch202 := batch207 ++ branch201
theorem pass202 : branch202.all c.good = true :=
  Fast.Guard.merge c batch207 branch201 price207 pass201

def branch203 := branch200 ++ branch202
theorem pass203 : branch203.all c.good = true :=
  Fast.Guard.merge c branch200 branch202 pass200 pass202

def branch204 := branch199 ++ branch203
theorem pass204 : branch204.all c.good = true :=
  Fast.Guard.merge c branch199 branch203 pass199 pass203

def branch205 := branch196 ++ branch204
theorem pass205 : branch205.all c.good = true :=
  Fast.Guard.merge c branch196 branch204 pass196 pass204

def branch206 := branch188 ++ branch205
theorem pass206 : branch206.all c.good = true :=
  Fast.Guard.merge c branch188 branch205 pass188 pass205

def branch207 := branch172 ++ branch206
theorem pass207 : branch207.all c.good = true :=
  Fast.Guard.merge c branch172 branch206 pass172 pass206

def branch208 := batch210 ++ batch211
theorem pass208 : branch208.all c.good = true :=
  Fast.Guard.merge c batch210 batch211 price210 price211

def branch209 := batch212 ++ batch213
theorem pass209 : branch209.all c.good = true :=
  Fast.Guard.merge c batch212 batch213 price212 price213

def branch210 := branch208 ++ branch209
theorem pass210 : branch210.all c.good = true :=
  Fast.Guard.merge c branch208 branch209 pass208 pass209

def branch211 := batch214 ++ batch215
theorem pass211 : branch211.all c.good = true :=
  Fast.Guard.merge c batch214 batch215 price214 price215

def branch212 := batch216 ++ batch217
theorem pass212 : branch212.all c.good = true :=
  Fast.Guard.merge c batch216 batch217 price216 price217

def branch213 := branch211 ++ branch212
theorem pass213 : branch213.all c.good = true :=
  Fast.Guard.merge c branch211 branch212 pass211 pass212

def branch214 := branch210 ++ branch213
theorem pass214 : branch214.all c.good = true :=
  Fast.Guard.merge c branch210 branch213 pass210 pass213

def branch215 := batch218 ++ batch219
theorem pass215 : branch215.all c.good = true :=
  Fast.Guard.merge c batch218 batch219 price218 price219

def branch216 := batch220 ++ batch221
theorem pass216 : branch216.all c.good = true :=
  Fast.Guard.merge c batch220 batch221 price220 price221

def branch217 := branch215 ++ branch216
theorem pass217 : branch217.all c.good = true :=
  Fast.Guard.merge c branch215 branch216 pass215 pass216

def branch218 := batch222 ++ batch223
theorem pass218 : branch218.all c.good = true :=
  Fast.Guard.merge c batch222 batch223 price222 price223

def branch219 := batch225 ++ batch226
theorem pass219 : branch219.all c.good = true :=
  Fast.Guard.merge c batch225 batch226 price225 price226

def branch220 := batch224 ++ branch219
theorem pass220 : branch220.all c.good = true :=
  Fast.Guard.merge c batch224 branch219 price224 pass219

def branch221 := branch218 ++ branch220
theorem pass221 : branch221.all c.good = true :=
  Fast.Guard.merge c branch218 branch220 pass218 pass220

def branch222 := branch217 ++ branch221
theorem pass222 : branch222.all c.good = true :=
  Fast.Guard.merge c branch217 branch221 pass217 pass221

def branch223 := branch214 ++ branch222
theorem pass223 : branch223.all c.good = true :=
  Fast.Guard.merge c branch214 branch222 pass214 pass222

def branch224 := batch227 ++ batch228
theorem pass224 : branch224.all c.good = true :=
  Fast.Guard.merge c batch227 batch228 price227 price228

def branch225 := batch229 ++ batch230
theorem pass225 : branch225.all c.good = true :=
  Fast.Guard.merge c batch229 batch230 price229 price230

def branch226 := branch224 ++ branch225
theorem pass226 : branch226.all c.good = true :=
  Fast.Guard.merge c branch224 branch225 pass224 pass225

def branch227 := batch231 ++ batch232
theorem pass227 : branch227.all c.good = true :=
  Fast.Guard.merge c batch231 batch232 price231 price232

def branch228 := batch234 ++ batch235
theorem pass228 : branch228.all c.good = true :=
  Fast.Guard.merge c batch234 batch235 price234 price235

def branch229 := batch233 ++ branch228
theorem pass229 : branch229.all c.good = true :=
  Fast.Guard.merge c batch233 branch228 price233 pass228

def branch230 := branch227 ++ branch229
theorem pass230 : branch230.all c.good = true :=
  Fast.Guard.merge c branch227 branch229 pass227 pass229

def branch231 := branch226 ++ branch230
theorem pass231 : branch231.all c.good = true :=
  Fast.Guard.merge c branch226 branch230 pass226 pass230

def branch232 := batch236 ++ batch237
theorem pass232 : branch232.all c.good = true :=
  Fast.Guard.merge c batch236 batch237 price236 price237

def branch233 := batch238 ++ batch239
theorem pass233 : branch233.all c.good = true :=
  Fast.Guard.merge c batch238 batch239 price238 price239

def branch234 := branch232 ++ branch233
theorem pass234 : branch234.all c.good = true :=
  Fast.Guard.merge c branch232 branch233 pass232 pass233

def branch235 := batch240 ++ batch241
theorem pass235 : branch235.all c.good = true :=
  Fast.Guard.merge c batch240 batch241 price240 price241

def branch236 := batch243 ++ batch244
theorem pass236 : branch236.all c.good = true :=
  Fast.Guard.merge c batch243 batch244 price243 price244

def branch237 := batch242 ++ branch236
theorem pass237 : branch237.all c.good = true :=
  Fast.Guard.merge c batch242 branch236 price242 pass236

def branch238 := branch235 ++ branch237
theorem pass238 : branch238.all c.good = true :=
  Fast.Guard.merge c branch235 branch237 pass235 pass237

def branch239 := branch234 ++ branch238
theorem pass239 : branch239.all c.good = true :=
  Fast.Guard.merge c branch234 branch238 pass234 pass238

def branch240 := branch231 ++ branch239
theorem pass240 : branch240.all c.good = true :=
  Fast.Guard.merge c branch231 branch239 pass231 pass239

def branch241 := branch223 ++ branch240
theorem pass241 : branch241.all c.good = true :=
  Fast.Guard.merge c branch223 branch240 pass223 pass240

def branch242 := batch245 ++ batch246
theorem pass242 : branch242.all c.good = true :=
  Fast.Guard.merge c batch245 batch246 price245 price246

def branch243 := batch247 ++ batch248
theorem pass243 : branch243.all c.good = true :=
  Fast.Guard.merge c batch247 batch248 price247 price248

def branch244 := branch242 ++ branch243
theorem pass244 : branch244.all c.good = true :=
  Fast.Guard.merge c branch242 branch243 pass242 pass243

def branch245 := batch249 ++ batch250
theorem pass245 : branch245.all c.good = true :=
  Fast.Guard.merge c batch249 batch250 price249 price250

def branch246 := batch251 ++ batch252
theorem pass246 : branch246.all c.good = true :=
  Fast.Guard.merge c batch251 batch252 price251 price252

def branch247 := branch245 ++ branch246
theorem pass247 : branch247.all c.good = true :=
  Fast.Guard.merge c branch245 branch246 pass245 pass246

def branch248 := branch244 ++ branch247
theorem pass248 : branch248.all c.good = true :=
  Fast.Guard.merge c branch244 branch247 pass244 pass247

def branch249 := batch253 ++ batch254
theorem pass249 : branch249.all c.good = true :=
  Fast.Guard.merge c batch253 batch254 price253 price254

def branch250 := batch255 ++ batch256
theorem pass250 : branch250.all c.good = true :=
  Fast.Guard.merge c batch255 batch256 price255 price256

def branch251 := branch249 ++ branch250
theorem pass251 : branch251.all c.good = true :=
  Fast.Guard.merge c branch249 branch250 pass249 pass250

def branch252 := batch257 ++ batch258
theorem pass252 : branch252.all c.good = true :=
  Fast.Guard.merge c batch257 batch258 price257 price258

def branch253 := batch260 ++ batch261
theorem pass253 : branch253.all c.good = true :=
  Fast.Guard.merge c batch260 batch261 price260 price261

def branch254 := batch259 ++ branch253
theorem pass254 : branch254.all c.good = true :=
  Fast.Guard.merge c batch259 branch253 price259 pass253

def branch255 := branch252 ++ branch254
theorem pass255 : branch255.all c.good = true :=
  Fast.Guard.merge c branch252 branch254 pass252 pass254

def branch256 := branch251 ++ branch255
theorem pass256 : branch256.all c.good = true :=
  Fast.Guard.merge c branch251 branch255 pass251 pass255

def branch257 := branch248 ++ branch256
theorem pass257 : branch257.all c.good = true :=
  Fast.Guard.merge c branch248 branch256 pass248 pass256

def branch258 := batch262 ++ batch263
theorem pass258 : branch258.all c.good = true :=
  Fast.Guard.merge c batch262 batch263 price262 price263

def branch259 := batch264 ++ batch265
theorem pass259 : branch259.all c.good = true :=
  Fast.Guard.merge c batch264 batch265 price264 price265

def branch260 := branch258 ++ branch259
theorem pass260 : branch260.all c.good = true :=
  Fast.Guard.merge c branch258 branch259 pass258 pass259

def branch261 := batch266 ++ batch267
theorem pass261 : branch261.all c.good = true :=
  Fast.Guard.merge c batch266 batch267 price266 price267

def branch262 := batch269 ++ batch270
theorem pass262 : branch262.all c.good = true :=
  Fast.Guard.merge c batch269 batch270 price269 price270

def branch263 := batch268 ++ branch262
theorem pass263 : branch263.all c.good = true :=
  Fast.Guard.merge c batch268 branch262 price268 pass262

def branch264 := branch261 ++ branch263
theorem pass264 : branch264.all c.good = true :=
  Fast.Guard.merge c branch261 branch263 pass261 pass263

def branch265 := branch260 ++ branch264
theorem pass265 : branch265.all c.good = true :=
  Fast.Guard.merge c branch260 branch264 pass260 pass264

def branch266 := batch271 ++ batch272
theorem pass266 : branch266.all c.good = true :=
  Fast.Guard.merge c batch271 batch272 price271 price272

def branch267 := batch273 ++ batch274
theorem pass267 : branch267.all c.good = true :=
  Fast.Guard.merge c batch273 batch274 price273 price274

def branch268 := branch266 ++ branch267
theorem pass268 : branch268.all c.good = true :=
  Fast.Guard.merge c branch266 branch267 pass266 pass267

def branch269 := batch275 ++ batch276
theorem pass269 : branch269.all c.good = true :=
  Fast.Guard.merge c batch275 batch276 price275 price276

def branch270 := batch278 ++ batch279
theorem pass270 : branch270.all c.good = true :=
  Fast.Guard.merge c batch278 batch279 price278 price279

def branch271 := batch277 ++ branch270
theorem pass271 : branch271.all c.good = true :=
  Fast.Guard.merge c batch277 branch270 price277 pass270

def branch272 := branch269 ++ branch271
theorem pass272 : branch272.all c.good = true :=
  Fast.Guard.merge c branch269 branch271 pass269 pass271

def branch273 := branch268 ++ branch272
theorem pass273 : branch273.all c.good = true :=
  Fast.Guard.merge c branch268 branch272 pass268 pass272

def branch274 := branch265 ++ branch273
theorem pass274 : branch274.all c.good = true :=
  Fast.Guard.merge c branch265 branch273 pass265 pass273

def branch275 := branch257 ++ branch274
theorem pass275 : branch275.all c.good = true :=
  Fast.Guard.merge c branch257 branch274 pass257 pass274

def branch276 := branch241 ++ branch275
theorem pass276 : branch276.all c.good = true :=
  Fast.Guard.merge c branch241 branch275 pass241 pass275

def branch277 := branch207 ++ branch276
theorem pass277 : branch277.all c.good = true :=
  Fast.Guard.merge c branch207 branch276 pass207 pass276

def branch278 := branch138 ++ branch277
theorem pass278 : branch278.all c.good = true :=
  Fast.Guard.merge c branch138 branch277 pass138 pass277

def stream := branch278
theorem prices : stream.all c.good = true := pass278
theorem boxes : V34Batch.fast stream [V34Batch.initial] = true := by decide +kernel
theorem accepted : c.accepted stream = true := Fast.Guard.pass boxes prices
end T17.PilotE22
