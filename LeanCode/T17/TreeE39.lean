import T17.TreeE39Rate000
import T17.TreeE39Rate001
import T17.TreeE39Rate002
import T17.TreeE39Rate003
import T17.TreeE39Rate004
import T17.TreeE39Rate005
import T17.TreeE39Rate006
import T17.TreeE39Rate007
import T17.TreeE39Rate008
import T17.TreeE39Rate009
import T17.TreeE39Rate010
import T17.TreeE39Rate011
import T17.TreeE39Rate012
import T17.TreeE39Rate013
import T17.TreeE39Rate014
import T17.TreeE39Rate015
import T17.TreeE39Rate016
import T17.TreeE39Rate017
import T17.TreeE39Rate018

namespace T17.PilotE39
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

def branch9 := batch11 ++ batch12
theorem pass9 : branch9.all c.good = true :=
  Fast.Guard.merge c batch11 batch12 price11 price12

def branch10 := branch8 ++ branch9
theorem pass10 : branch10.all c.good = true :=
  Fast.Guard.merge c branch8 branch9 pass8 pass9

def branch11 := batch13 ++ batch14
theorem pass11 : branch11.all c.good = true :=
  Fast.Guard.merge c batch13 batch14 price13 price14

def branch12 := batch16 ++ batch17
theorem pass12 : branch12.all c.good = true :=
  Fast.Guard.merge c batch16 batch17 price16 price17

def branch13 := batch15 ++ branch12
theorem pass13 : branch13.all c.good = true :=
  Fast.Guard.merge c batch15 branch12 price15 pass12

def branch14 := branch11 ++ branch13
theorem pass14 : branch14.all c.good = true :=
  Fast.Guard.merge c branch11 branch13 pass11 pass13

def branch15 := branch10 ++ branch14
theorem pass15 : branch15.all c.good = true :=
  Fast.Guard.merge c branch10 branch14 pass10 pass14

def branch16 := branch7 ++ branch15
theorem pass16 : branch16.all c.good = true :=
  Fast.Guard.merge c branch7 branch15 pass7 pass15

def branch17 := batch18 ++ batch19
theorem pass17 : branch17.all c.good = true :=
  Fast.Guard.merge c batch18 batch19 price18 price19

def branch18 := batch20 ++ batch21
theorem pass18 : branch18.all c.good = true :=
  Fast.Guard.merge c batch20 batch21 price20 price21

def branch19 := branch17 ++ branch18
theorem pass19 : branch19.all c.good = true :=
  Fast.Guard.merge c branch17 branch18 pass17 pass18

def branch20 := batch22 ++ batch23
theorem pass20 : branch20.all c.good = true :=
  Fast.Guard.merge c batch22 batch23 price22 price23

def branch21 := batch25 ++ batch26
theorem pass21 : branch21.all c.good = true :=
  Fast.Guard.merge c batch25 batch26 price25 price26

def branch22 := batch24 ++ branch21
theorem pass22 : branch22.all c.good = true :=
  Fast.Guard.merge c batch24 branch21 price24 pass21

def branch23 := branch20 ++ branch22
theorem pass23 : branch23.all c.good = true :=
  Fast.Guard.merge c branch20 branch22 pass20 pass22

def branch24 := branch19 ++ branch23
theorem pass24 : branch24.all c.good = true :=
  Fast.Guard.merge c branch19 branch23 pass19 pass23

def branch25 := batch27 ++ batch28
theorem pass25 : branch25.all c.good = true :=
  Fast.Guard.merge c batch27 batch28 price27 price28

def branch26 := batch30 ++ batch31
theorem pass26 : branch26.all c.good = true :=
  Fast.Guard.merge c batch30 batch31 price30 price31

def branch27 := batch29 ++ branch26
theorem pass27 : branch27.all c.good = true :=
  Fast.Guard.merge c batch29 branch26 price29 pass26

def branch28 := branch25 ++ branch27
theorem pass28 : branch28.all c.good = true :=
  Fast.Guard.merge c branch25 branch27 pass25 pass27

def branch29 := batch32 ++ batch33
theorem pass29 : branch29.all c.good = true :=
  Fast.Guard.merge c batch32 batch33 price32 price33

def branch30 := batch35 ++ batch36
theorem pass30 : branch30.all c.good = true :=
  Fast.Guard.merge c batch35 batch36 price35 price36

def branch31 := batch34 ++ branch30
theorem pass31 : branch31.all c.good = true :=
  Fast.Guard.merge c batch34 branch30 price34 pass30

def branch32 := branch29 ++ branch31
theorem pass32 : branch32.all c.good = true :=
  Fast.Guard.merge c branch29 branch31 pass29 pass31

def branch33 := branch28 ++ branch32
theorem pass33 : branch33.all c.good = true :=
  Fast.Guard.merge c branch28 branch32 pass28 pass32

def branch34 := branch24 ++ branch33
theorem pass34 : branch34.all c.good = true :=
  Fast.Guard.merge c branch24 branch33 pass24 pass33

def branch35 := branch16 ++ branch34
theorem pass35 : branch35.all c.good = true :=
  Fast.Guard.merge c branch16 branch34 pass16 pass34

def branch36 := batch37 ++ batch38
theorem pass36 : branch36.all c.good = true :=
  Fast.Guard.merge c batch37 batch38 price37 price38

def branch37 := batch39 ++ batch40
theorem pass37 : branch37.all c.good = true :=
  Fast.Guard.merge c batch39 batch40 price39 price40

def branch38 := branch36 ++ branch37
theorem pass38 : branch38.all c.good = true :=
  Fast.Guard.merge c branch36 branch37 pass36 pass37

def branch39 := batch41 ++ batch42
theorem pass39 : branch39.all c.good = true :=
  Fast.Guard.merge c batch41 batch42 price41 price42

def branch40 := batch44 ++ batch45
theorem pass40 : branch40.all c.good = true :=
  Fast.Guard.merge c batch44 batch45 price44 price45

def branch41 := batch43 ++ branch40
theorem pass41 : branch41.all c.good = true :=
  Fast.Guard.merge c batch43 branch40 price43 pass40

def branch42 := branch39 ++ branch41
theorem pass42 : branch42.all c.good = true :=
  Fast.Guard.merge c branch39 branch41 pass39 pass41

def branch43 := branch38 ++ branch42
theorem pass43 : branch43.all c.good = true :=
  Fast.Guard.merge c branch38 branch42 pass38 pass42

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

def branch48 := batch51 ++ batch52
theorem pass48 : branch48.all c.good = true :=
  Fast.Guard.merge c batch51 batch52 price51 price52

def branch49 := batch54 ++ batch55
theorem pass49 : branch49.all c.good = true :=
  Fast.Guard.merge c batch54 batch55 price54 price55

def branch50 := batch53 ++ branch49
theorem pass50 : branch50.all c.good = true :=
  Fast.Guard.merge c batch53 branch49 price53 pass49

def branch51 := branch48 ++ branch50
theorem pass51 : branch51.all c.good = true :=
  Fast.Guard.merge c branch48 branch50 pass48 pass50

def branch52 := branch47 ++ branch51
theorem pass52 : branch52.all c.good = true :=
  Fast.Guard.merge c branch47 branch51 pass47 pass51

def branch53 := branch43 ++ branch52
theorem pass53 : branch53.all c.good = true :=
  Fast.Guard.merge c branch43 branch52 pass43 pass52

def branch54 := batch56 ++ batch57
theorem pass54 : branch54.all c.good = true :=
  Fast.Guard.merge c batch56 batch57 price56 price57

def branch55 := batch58 ++ batch59
theorem pass55 : branch55.all c.good = true :=
  Fast.Guard.merge c batch58 batch59 price58 price59

def branch56 := branch54 ++ branch55
theorem pass56 : branch56.all c.good = true :=
  Fast.Guard.merge c branch54 branch55 pass54 pass55

def branch57 := batch60 ++ batch61
theorem pass57 : branch57.all c.good = true :=
  Fast.Guard.merge c batch60 batch61 price60 price61

def branch58 := batch63 ++ batch64
theorem pass58 : branch58.all c.good = true :=
  Fast.Guard.merge c batch63 batch64 price63 price64

def branch59 := batch62 ++ branch58
theorem pass59 : branch59.all c.good = true :=
  Fast.Guard.merge c batch62 branch58 price62 pass58

def branch60 := branch57 ++ branch59
theorem pass60 : branch60.all c.good = true :=
  Fast.Guard.merge c branch57 branch59 pass57 pass59

def branch61 := branch56 ++ branch60
theorem pass61 : branch61.all c.good = true :=
  Fast.Guard.merge c branch56 branch60 pass56 pass60

def branch62 := batch65 ++ batch66
theorem pass62 : branch62.all c.good = true :=
  Fast.Guard.merge c batch65 batch66 price65 price66

def branch63 := batch68 ++ batch69
theorem pass63 : branch63.all c.good = true :=
  Fast.Guard.merge c batch68 batch69 price68 price69

def branch64 := batch67 ++ branch63
theorem pass64 : branch64.all c.good = true :=
  Fast.Guard.merge c batch67 branch63 price67 pass63

def branch65 := branch62 ++ branch64
theorem pass65 : branch65.all c.good = true :=
  Fast.Guard.merge c branch62 branch64 pass62 pass64

def branch66 := batch70 ++ batch71
theorem pass66 : branch66.all c.good = true :=
  Fast.Guard.merge c batch70 batch71 price70 price71

def branch67 := batch73 ++ batch74
theorem pass67 : branch67.all c.good = true :=
  Fast.Guard.merge c batch73 batch74 price73 price74

def branch68 := batch72 ++ branch67
theorem pass68 : branch68.all c.good = true :=
  Fast.Guard.merge c batch72 branch67 price72 pass67

def branch69 := branch66 ++ branch68
theorem pass69 : branch69.all c.good = true :=
  Fast.Guard.merge c branch66 branch68 pass66 pass68

def branch70 := branch65 ++ branch69
theorem pass70 : branch70.all c.good = true :=
  Fast.Guard.merge c branch65 branch69 pass65 pass69

def branch71 := branch61 ++ branch70
theorem pass71 : branch71.all c.good = true :=
  Fast.Guard.merge c branch61 branch70 pass61 pass70

def branch72 := branch53 ++ branch71
theorem pass72 : branch72.all c.good = true :=
  Fast.Guard.merge c branch53 branch71 pass53 pass71

def branch73 := branch35 ++ branch72
theorem pass73 : branch73.all c.good = true :=
  Fast.Guard.merge c branch35 branch72 pass35 pass72

def branch74 := batch75 ++ batch76
theorem pass74 : branch74.all c.good = true :=
  Fast.Guard.merge c batch75 batch76 price75 price76

def branch75 := batch77 ++ batch78
theorem pass75 : branch75.all c.good = true :=
  Fast.Guard.merge c batch77 batch78 price77 price78

def branch76 := branch74 ++ branch75
theorem pass76 : branch76.all c.good = true :=
  Fast.Guard.merge c branch74 branch75 pass74 pass75

def branch77 := batch79 ++ batch80
theorem pass77 : branch77.all c.good = true :=
  Fast.Guard.merge c batch79 batch80 price79 price80

def branch78 := batch82 ++ batch83
theorem pass78 : branch78.all c.good = true :=
  Fast.Guard.merge c batch82 batch83 price82 price83

def branch79 := batch81 ++ branch78
theorem pass79 : branch79.all c.good = true :=
  Fast.Guard.merge c batch81 branch78 price81 pass78

def branch80 := branch77 ++ branch79
theorem pass80 : branch80.all c.good = true :=
  Fast.Guard.merge c branch77 branch79 pass77 pass79

def branch81 := branch76 ++ branch80
theorem pass81 : branch81.all c.good = true :=
  Fast.Guard.merge c branch76 branch80 pass76 pass80

def branch82 := batch84 ++ batch85
theorem pass82 : branch82.all c.good = true :=
  Fast.Guard.merge c batch84 batch85 price84 price85

def branch83 := batch87 ++ batch88
theorem pass83 : branch83.all c.good = true :=
  Fast.Guard.merge c batch87 batch88 price87 price88

def branch84 := batch86 ++ branch83
theorem pass84 : branch84.all c.good = true :=
  Fast.Guard.merge c batch86 branch83 price86 pass83

def branch85 := branch82 ++ branch84
theorem pass85 : branch85.all c.good = true :=
  Fast.Guard.merge c branch82 branch84 pass82 pass84

def branch86 := batch89 ++ batch90
theorem pass86 : branch86.all c.good = true :=
  Fast.Guard.merge c batch89 batch90 price89 price90

def branch87 := batch92 ++ batch93
theorem pass87 : branch87.all c.good = true :=
  Fast.Guard.merge c batch92 batch93 price92 price93

def branch88 := batch91 ++ branch87
theorem pass88 : branch88.all c.good = true :=
  Fast.Guard.merge c batch91 branch87 price91 pass87

def branch89 := branch86 ++ branch88
theorem pass89 : branch89.all c.good = true :=
  Fast.Guard.merge c branch86 branch88 pass86 pass88

def branch90 := branch85 ++ branch89
theorem pass90 : branch90.all c.good = true :=
  Fast.Guard.merge c branch85 branch89 pass85 pass89

def branch91 := branch81 ++ branch90
theorem pass91 : branch91.all c.good = true :=
  Fast.Guard.merge c branch81 branch90 pass81 pass90

def branch92 := batch94 ++ batch95
theorem pass92 : branch92.all c.good = true :=
  Fast.Guard.merge c batch94 batch95 price94 price95

def branch93 := batch96 ++ batch97
theorem pass93 : branch93.all c.good = true :=
  Fast.Guard.merge c batch96 batch97 price96 price97

def branch94 := branch92 ++ branch93
theorem pass94 : branch94.all c.good = true :=
  Fast.Guard.merge c branch92 branch93 pass92 pass93

def branch95 := batch98 ++ batch99
theorem pass95 : branch95.all c.good = true :=
  Fast.Guard.merge c batch98 batch99 price98 price99

def branch96 := batch101 ++ batch102
theorem pass96 : branch96.all c.good = true :=
  Fast.Guard.merge c batch101 batch102 price101 price102

def branch97 := batch100 ++ branch96
theorem pass97 : branch97.all c.good = true :=
  Fast.Guard.merge c batch100 branch96 price100 pass96

def branch98 := branch95 ++ branch97
theorem pass98 : branch98.all c.good = true :=
  Fast.Guard.merge c branch95 branch97 pass95 pass97

def branch99 := branch94 ++ branch98
theorem pass99 : branch99.all c.good = true :=
  Fast.Guard.merge c branch94 branch98 pass94 pass98

def branch100 := batch103 ++ batch104
theorem pass100 : branch100.all c.good = true :=
  Fast.Guard.merge c batch103 batch104 price103 price104

def branch101 := batch106 ++ batch107
theorem pass101 : branch101.all c.good = true :=
  Fast.Guard.merge c batch106 batch107 price106 price107

def branch102 := batch105 ++ branch101
theorem pass102 : branch102.all c.good = true :=
  Fast.Guard.merge c batch105 branch101 price105 pass101

def branch103 := branch100 ++ branch102
theorem pass103 : branch103.all c.good = true :=
  Fast.Guard.merge c branch100 branch102 pass100 pass102

def branch104 := batch108 ++ batch109
theorem pass104 : branch104.all c.good = true :=
  Fast.Guard.merge c batch108 batch109 price108 price109

def branch105 := batch111 ++ batch112
theorem pass105 : branch105.all c.good = true :=
  Fast.Guard.merge c batch111 batch112 price111 price112

def branch106 := batch110 ++ branch105
theorem pass106 : branch106.all c.good = true :=
  Fast.Guard.merge c batch110 branch105 price110 pass105

def branch107 := branch104 ++ branch106
theorem pass107 : branch107.all c.good = true :=
  Fast.Guard.merge c branch104 branch106 pass104 pass106

def branch108 := branch103 ++ branch107
theorem pass108 : branch108.all c.good = true :=
  Fast.Guard.merge c branch103 branch107 pass103 pass107

def branch109 := branch99 ++ branch108
theorem pass109 : branch109.all c.good = true :=
  Fast.Guard.merge c branch99 branch108 pass99 pass108

def branch110 := branch91 ++ branch109
theorem pass110 : branch110.all c.good = true :=
  Fast.Guard.merge c branch91 branch109 pass91 pass109

def branch111 := batch113 ++ batch114
theorem pass111 : branch111.all c.good = true :=
  Fast.Guard.merge c batch113 batch114 price113 price114

def branch112 := batch115 ++ batch116
theorem pass112 : branch112.all c.good = true :=
  Fast.Guard.merge c batch115 batch116 price115 price116

def branch113 := branch111 ++ branch112
theorem pass113 : branch113.all c.good = true :=
  Fast.Guard.merge c branch111 branch112 pass111 pass112

def branch114 := batch117 ++ batch118
theorem pass114 : branch114.all c.good = true :=
  Fast.Guard.merge c batch117 batch118 price117 price118

def branch115 := batch120 ++ batch121
theorem pass115 : branch115.all c.good = true :=
  Fast.Guard.merge c batch120 batch121 price120 price121

def branch116 := batch119 ++ branch115
theorem pass116 : branch116.all c.good = true :=
  Fast.Guard.merge c batch119 branch115 price119 pass115

def branch117 := branch114 ++ branch116
theorem pass117 : branch117.all c.good = true :=
  Fast.Guard.merge c branch114 branch116 pass114 pass116

def branch118 := branch113 ++ branch117
theorem pass118 : branch118.all c.good = true :=
  Fast.Guard.merge c branch113 branch117 pass113 pass117

def branch119 := batch122 ++ batch123
theorem pass119 : branch119.all c.good = true :=
  Fast.Guard.merge c batch122 batch123 price122 price123

def branch120 := batch125 ++ batch126
theorem pass120 : branch120.all c.good = true :=
  Fast.Guard.merge c batch125 batch126 price125 price126

def branch121 := batch124 ++ branch120
theorem pass121 : branch121.all c.good = true :=
  Fast.Guard.merge c batch124 branch120 price124 pass120

def branch122 := branch119 ++ branch121
theorem pass122 : branch122.all c.good = true :=
  Fast.Guard.merge c branch119 branch121 pass119 pass121

def branch123 := batch127 ++ batch128
theorem pass123 : branch123.all c.good = true :=
  Fast.Guard.merge c batch127 batch128 price127 price128

def branch124 := batch130 ++ batch131
theorem pass124 : branch124.all c.good = true :=
  Fast.Guard.merge c batch130 batch131 price130 price131

def branch125 := batch129 ++ branch124
theorem pass125 : branch125.all c.good = true :=
  Fast.Guard.merge c batch129 branch124 price129 pass124

def branch126 := branch123 ++ branch125
theorem pass126 : branch126.all c.good = true :=
  Fast.Guard.merge c branch123 branch125 pass123 pass125

def branch127 := branch122 ++ branch126
theorem pass127 : branch127.all c.good = true :=
  Fast.Guard.merge c branch122 branch126 pass122 pass126

def branch128 := branch118 ++ branch127
theorem pass128 : branch128.all c.good = true :=
  Fast.Guard.merge c branch118 branch127 pass118 pass127

def branch129 := batch132 ++ batch133
theorem pass129 : branch129.all c.good = true :=
  Fast.Guard.merge c batch132 batch133 price132 price133

def branch130 := batch134 ++ batch135
theorem pass130 : branch130.all c.good = true :=
  Fast.Guard.merge c batch134 batch135 price134 price135

def branch131 := branch129 ++ branch130
theorem pass131 : branch131.all c.good = true :=
  Fast.Guard.merge c branch129 branch130 pass129 pass130

def branch132 := batch136 ++ batch137
theorem pass132 : branch132.all c.good = true :=
  Fast.Guard.merge c batch136 batch137 price136 price137

def branch133 := batch139 ++ batch140
theorem pass133 : branch133.all c.good = true :=
  Fast.Guard.merge c batch139 batch140 price139 price140

def branch134 := batch138 ++ branch133
theorem pass134 : branch134.all c.good = true :=
  Fast.Guard.merge c batch138 branch133 price138 pass133

def branch135 := branch132 ++ branch134
theorem pass135 : branch135.all c.good = true :=
  Fast.Guard.merge c branch132 branch134 pass132 pass134

def branch136 := branch131 ++ branch135
theorem pass136 : branch136.all c.good = true :=
  Fast.Guard.merge c branch131 branch135 pass131 pass135

def branch137 := batch141 ++ batch142
theorem pass137 : branch137.all c.good = true :=
  Fast.Guard.merge c batch141 batch142 price141 price142

def branch138 := batch144 ++ batch145
theorem pass138 : branch138.all c.good = true :=
  Fast.Guard.merge c batch144 batch145 price144 price145

def branch139 := batch143 ++ branch138
theorem pass139 : branch139.all c.good = true :=
  Fast.Guard.merge c batch143 branch138 price143 pass138

def branch140 := branch137 ++ branch139
theorem pass140 : branch140.all c.good = true :=
  Fast.Guard.merge c branch137 branch139 pass137 pass139

def branch141 := batch146 ++ batch147
theorem pass141 : branch141.all c.good = true :=
  Fast.Guard.merge c batch146 batch147 price146 price147

def branch142 := batch149 ++ batch150
theorem pass142 : branch142.all c.good = true :=
  Fast.Guard.merge c batch149 batch150 price149 price150

def branch143 := batch148 ++ branch142
theorem pass143 : branch143.all c.good = true :=
  Fast.Guard.merge c batch148 branch142 price148 pass142

def branch144 := branch141 ++ branch143
theorem pass144 : branch144.all c.good = true :=
  Fast.Guard.merge c branch141 branch143 pass141 pass143

def branch145 := branch140 ++ branch144
theorem pass145 : branch145.all c.good = true :=
  Fast.Guard.merge c branch140 branch144 pass140 pass144

def branch146 := branch136 ++ branch145
theorem pass146 : branch146.all c.good = true :=
  Fast.Guard.merge c branch136 branch145 pass136 pass145

def branch147 := branch128 ++ branch146
theorem pass147 : branch147.all c.good = true :=
  Fast.Guard.merge c branch128 branch146 pass128 pass146

def branch148 := branch110 ++ branch147
theorem pass148 : branch148.all c.good = true :=
  Fast.Guard.merge c branch110 branch147 pass110 pass147

def branch149 := branch73 ++ branch148
theorem pass149 : branch149.all c.good = true :=
  Fast.Guard.merge c branch73 branch148 pass73 pass148

def branch150 := batch151 ++ batch152
theorem pass150 : branch150.all c.good = true :=
  Fast.Guard.merge c batch151 batch152 price151 price152

def branch151 := batch153 ++ batch154
theorem pass151 : branch151.all c.good = true :=
  Fast.Guard.merge c batch153 batch154 price153 price154

def branch152 := branch150 ++ branch151
theorem pass152 : branch152.all c.good = true :=
  Fast.Guard.merge c branch150 branch151 pass150 pass151

def branch153 := batch155 ++ batch156
theorem pass153 : branch153.all c.good = true :=
  Fast.Guard.merge c batch155 batch156 price155 price156

def branch154 := batch158 ++ batch159
theorem pass154 : branch154.all c.good = true :=
  Fast.Guard.merge c batch158 batch159 price158 price159

def branch155 := batch157 ++ branch154
theorem pass155 : branch155.all c.good = true :=
  Fast.Guard.merge c batch157 branch154 price157 pass154

def branch156 := branch153 ++ branch155
theorem pass156 : branch156.all c.good = true :=
  Fast.Guard.merge c branch153 branch155 pass153 pass155

def branch157 := branch152 ++ branch156
theorem pass157 : branch157.all c.good = true :=
  Fast.Guard.merge c branch152 branch156 pass152 pass156

def branch158 := batch160 ++ batch161
theorem pass158 : branch158.all c.good = true :=
  Fast.Guard.merge c batch160 batch161 price160 price161

def branch159 := batch163 ++ batch164
theorem pass159 : branch159.all c.good = true :=
  Fast.Guard.merge c batch163 batch164 price163 price164

def branch160 := batch162 ++ branch159
theorem pass160 : branch160.all c.good = true :=
  Fast.Guard.merge c batch162 branch159 price162 pass159

def branch161 := branch158 ++ branch160
theorem pass161 : branch161.all c.good = true :=
  Fast.Guard.merge c branch158 branch160 pass158 pass160

def branch162 := batch165 ++ batch166
theorem pass162 : branch162.all c.good = true :=
  Fast.Guard.merge c batch165 batch166 price165 price166

def branch163 := batch168 ++ batch169
theorem pass163 : branch163.all c.good = true :=
  Fast.Guard.merge c batch168 batch169 price168 price169

def branch164 := batch167 ++ branch163
theorem pass164 : branch164.all c.good = true :=
  Fast.Guard.merge c batch167 branch163 price167 pass163

def branch165 := branch162 ++ branch164
theorem pass165 : branch165.all c.good = true :=
  Fast.Guard.merge c branch162 branch164 pass162 pass164

def branch166 := branch161 ++ branch165
theorem pass166 : branch166.all c.good = true :=
  Fast.Guard.merge c branch161 branch165 pass161 pass165

def branch167 := branch157 ++ branch166
theorem pass167 : branch167.all c.good = true :=
  Fast.Guard.merge c branch157 branch166 pass157 pass166

def branch168 := batch170 ++ batch171
theorem pass168 : branch168.all c.good = true :=
  Fast.Guard.merge c batch170 batch171 price170 price171

def branch169 := batch172 ++ batch173
theorem pass169 : branch169.all c.good = true :=
  Fast.Guard.merge c batch172 batch173 price172 price173

def branch170 := branch168 ++ branch169
theorem pass170 : branch170.all c.good = true :=
  Fast.Guard.merge c branch168 branch169 pass168 pass169

def branch171 := batch174 ++ batch175
theorem pass171 : branch171.all c.good = true :=
  Fast.Guard.merge c batch174 batch175 price174 price175

def branch172 := batch177 ++ batch178
theorem pass172 : branch172.all c.good = true :=
  Fast.Guard.merge c batch177 batch178 price177 price178

def branch173 := batch176 ++ branch172
theorem pass173 : branch173.all c.good = true :=
  Fast.Guard.merge c batch176 branch172 price176 pass172

def branch174 := branch171 ++ branch173
theorem pass174 : branch174.all c.good = true :=
  Fast.Guard.merge c branch171 branch173 pass171 pass173

def branch175 := branch170 ++ branch174
theorem pass175 : branch175.all c.good = true :=
  Fast.Guard.merge c branch170 branch174 pass170 pass174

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

def branch180 := batch184 ++ batch185
theorem pass180 : branch180.all c.good = true :=
  Fast.Guard.merge c batch184 batch185 price184 price185

def branch181 := batch187 ++ batch188
theorem pass181 : branch181.all c.good = true :=
  Fast.Guard.merge c batch187 batch188 price187 price188

def branch182 := batch186 ++ branch181
theorem pass182 : branch182.all c.good = true :=
  Fast.Guard.merge c batch186 branch181 price186 pass181

def branch183 := branch180 ++ branch182
theorem pass183 : branch183.all c.good = true :=
  Fast.Guard.merge c branch180 branch182 pass180 pass182

def branch184 := branch179 ++ branch183
theorem pass184 : branch184.all c.good = true :=
  Fast.Guard.merge c branch179 branch183 pass179 pass183

def branch185 := branch175 ++ branch184
theorem pass185 : branch185.all c.good = true :=
  Fast.Guard.merge c branch175 branch184 pass175 pass184

def branch186 := branch167 ++ branch185
theorem pass186 : branch186.all c.good = true :=
  Fast.Guard.merge c branch167 branch185 pass167 pass185

def branch187 := batch189 ++ batch190
theorem pass187 : branch187.all c.good = true :=
  Fast.Guard.merge c batch189 batch190 price189 price190

def branch188 := batch191 ++ batch192
theorem pass188 : branch188.all c.good = true :=
  Fast.Guard.merge c batch191 batch192 price191 price192

def branch189 := branch187 ++ branch188
theorem pass189 : branch189.all c.good = true :=
  Fast.Guard.merge c branch187 branch188 pass187 pass188

def branch190 := batch193 ++ batch194
theorem pass190 : branch190.all c.good = true :=
  Fast.Guard.merge c batch193 batch194 price193 price194

def branch191 := batch196 ++ batch197
theorem pass191 : branch191.all c.good = true :=
  Fast.Guard.merge c batch196 batch197 price196 price197

def branch192 := batch195 ++ branch191
theorem pass192 : branch192.all c.good = true :=
  Fast.Guard.merge c batch195 branch191 price195 pass191

def branch193 := branch190 ++ branch192
theorem pass193 : branch193.all c.good = true :=
  Fast.Guard.merge c branch190 branch192 pass190 pass192

def branch194 := branch189 ++ branch193
theorem pass194 : branch194.all c.good = true :=
  Fast.Guard.merge c branch189 branch193 pass189 pass193

def branch195 := batch198 ++ batch199
theorem pass195 : branch195.all c.good = true :=
  Fast.Guard.merge c batch198 batch199 price198 price199

def branch196 := batch201 ++ batch202
theorem pass196 : branch196.all c.good = true :=
  Fast.Guard.merge c batch201 batch202 price201 price202

def branch197 := batch200 ++ branch196
theorem pass197 : branch197.all c.good = true :=
  Fast.Guard.merge c batch200 branch196 price200 pass196

def branch198 := branch195 ++ branch197
theorem pass198 : branch198.all c.good = true :=
  Fast.Guard.merge c branch195 branch197 pass195 pass197

def branch199 := batch203 ++ batch204
theorem pass199 : branch199.all c.good = true :=
  Fast.Guard.merge c batch203 batch204 price203 price204

def branch200 := batch206 ++ batch207
theorem pass200 : branch200.all c.good = true :=
  Fast.Guard.merge c batch206 batch207 price206 price207

def branch201 := batch205 ++ branch200
theorem pass201 : branch201.all c.good = true :=
  Fast.Guard.merge c batch205 branch200 price205 pass200

def branch202 := branch199 ++ branch201
theorem pass202 : branch202.all c.good = true :=
  Fast.Guard.merge c branch199 branch201 pass199 pass201

def branch203 := branch198 ++ branch202
theorem pass203 : branch203.all c.good = true :=
  Fast.Guard.merge c branch198 branch202 pass198 pass202

def branch204 := branch194 ++ branch203
theorem pass204 : branch204.all c.good = true :=
  Fast.Guard.merge c branch194 branch203 pass194 pass203

def branch205 := batch208 ++ batch209
theorem pass205 : branch205.all c.good = true :=
  Fast.Guard.merge c batch208 batch209 price208 price209

def branch206 := batch210 ++ batch211
theorem pass206 : branch206.all c.good = true :=
  Fast.Guard.merge c batch210 batch211 price210 price211

def branch207 := branch205 ++ branch206
theorem pass207 : branch207.all c.good = true :=
  Fast.Guard.merge c branch205 branch206 pass205 pass206

def branch208 := batch212 ++ batch213
theorem pass208 : branch208.all c.good = true :=
  Fast.Guard.merge c batch212 batch213 price212 price213

def branch209 := batch215 ++ batch216
theorem pass209 : branch209.all c.good = true :=
  Fast.Guard.merge c batch215 batch216 price215 price216

def branch210 := batch214 ++ branch209
theorem pass210 : branch210.all c.good = true :=
  Fast.Guard.merge c batch214 branch209 price214 pass209

def branch211 := branch208 ++ branch210
theorem pass211 : branch211.all c.good = true :=
  Fast.Guard.merge c branch208 branch210 pass208 pass210

def branch212 := branch207 ++ branch211
theorem pass212 : branch212.all c.good = true :=
  Fast.Guard.merge c branch207 branch211 pass207 pass211

def branch213 := batch217 ++ batch218
theorem pass213 : branch213.all c.good = true :=
  Fast.Guard.merge c batch217 batch218 price217 price218

def branch214 := batch220 ++ batch221
theorem pass214 : branch214.all c.good = true :=
  Fast.Guard.merge c batch220 batch221 price220 price221

def branch215 := batch219 ++ branch214
theorem pass215 : branch215.all c.good = true :=
  Fast.Guard.merge c batch219 branch214 price219 pass214

def branch216 := branch213 ++ branch215
theorem pass216 : branch216.all c.good = true :=
  Fast.Guard.merge c branch213 branch215 pass213 pass215

def branch217 := batch222 ++ batch223
theorem pass217 : branch217.all c.good = true :=
  Fast.Guard.merge c batch222 batch223 price222 price223

def branch218 := batch225 ++ batch226
theorem pass218 : branch218.all c.good = true :=
  Fast.Guard.merge c batch225 batch226 price225 price226

def branch219 := batch224 ++ branch218
theorem pass219 : branch219.all c.good = true :=
  Fast.Guard.merge c batch224 branch218 price224 pass218

def branch220 := branch217 ++ branch219
theorem pass220 : branch220.all c.good = true :=
  Fast.Guard.merge c branch217 branch219 pass217 pass219

def branch221 := branch216 ++ branch220
theorem pass221 : branch221.all c.good = true :=
  Fast.Guard.merge c branch216 branch220 pass216 pass220

def branch222 := branch212 ++ branch221
theorem pass222 : branch222.all c.good = true :=
  Fast.Guard.merge c branch212 branch221 pass212 pass221

def branch223 := branch204 ++ branch222
theorem pass223 : branch223.all c.good = true :=
  Fast.Guard.merge c branch204 branch222 pass204 pass222

def branch224 := branch186 ++ branch223
theorem pass224 : branch224.all c.good = true :=
  Fast.Guard.merge c branch186 branch223 pass186 pass223

def branch225 := batch227 ++ batch228
theorem pass225 : branch225.all c.good = true :=
  Fast.Guard.merge c batch227 batch228 price227 price228

def branch226 := batch229 ++ batch230
theorem pass226 : branch226.all c.good = true :=
  Fast.Guard.merge c batch229 batch230 price229 price230

def branch227 := branch225 ++ branch226
theorem pass227 : branch227.all c.good = true :=
  Fast.Guard.merge c branch225 branch226 pass225 pass226

def branch228 := batch231 ++ batch232
theorem pass228 : branch228.all c.good = true :=
  Fast.Guard.merge c batch231 batch232 price231 price232

def branch229 := batch234 ++ batch235
theorem pass229 : branch229.all c.good = true :=
  Fast.Guard.merge c batch234 batch235 price234 price235

def branch230 := batch233 ++ branch229
theorem pass230 : branch230.all c.good = true :=
  Fast.Guard.merge c batch233 branch229 price233 pass229

def branch231 := branch228 ++ branch230
theorem pass231 : branch231.all c.good = true :=
  Fast.Guard.merge c branch228 branch230 pass228 pass230

def branch232 := branch227 ++ branch231
theorem pass232 : branch232.all c.good = true :=
  Fast.Guard.merge c branch227 branch231 pass227 pass231

def branch233 := batch236 ++ batch237
theorem pass233 : branch233.all c.good = true :=
  Fast.Guard.merge c batch236 batch237 price236 price237

def branch234 := batch239 ++ batch240
theorem pass234 : branch234.all c.good = true :=
  Fast.Guard.merge c batch239 batch240 price239 price240

def branch235 := batch238 ++ branch234
theorem pass235 : branch235.all c.good = true :=
  Fast.Guard.merge c batch238 branch234 price238 pass234

def branch236 := branch233 ++ branch235
theorem pass236 : branch236.all c.good = true :=
  Fast.Guard.merge c branch233 branch235 pass233 pass235

def branch237 := batch241 ++ batch242
theorem pass237 : branch237.all c.good = true :=
  Fast.Guard.merge c batch241 batch242 price241 price242

def branch238 := batch244 ++ batch245
theorem pass238 : branch238.all c.good = true :=
  Fast.Guard.merge c batch244 batch245 price244 price245

def branch239 := batch243 ++ branch238
theorem pass239 : branch239.all c.good = true :=
  Fast.Guard.merge c batch243 branch238 price243 pass238

def branch240 := branch237 ++ branch239
theorem pass240 : branch240.all c.good = true :=
  Fast.Guard.merge c branch237 branch239 pass237 pass239

def branch241 := branch236 ++ branch240
theorem pass241 : branch241.all c.good = true :=
  Fast.Guard.merge c branch236 branch240 pass236 pass240

def branch242 := branch232 ++ branch241
theorem pass242 : branch242.all c.good = true :=
  Fast.Guard.merge c branch232 branch241 pass232 pass241

def branch243 := batch246 ++ batch247
theorem pass243 : branch243.all c.good = true :=
  Fast.Guard.merge c batch246 batch247 price246 price247

def branch244 := batch248 ++ batch249
theorem pass244 : branch244.all c.good = true :=
  Fast.Guard.merge c batch248 batch249 price248 price249

def branch245 := branch243 ++ branch244
theorem pass245 : branch245.all c.good = true :=
  Fast.Guard.merge c branch243 branch244 pass243 pass244

def branch246 := batch250 ++ batch251
theorem pass246 : branch246.all c.good = true :=
  Fast.Guard.merge c batch250 batch251 price250 price251

def branch247 := batch253 ++ batch254
theorem pass247 : branch247.all c.good = true :=
  Fast.Guard.merge c batch253 batch254 price253 price254

def branch248 := batch252 ++ branch247
theorem pass248 : branch248.all c.good = true :=
  Fast.Guard.merge c batch252 branch247 price252 pass247

def branch249 := branch246 ++ branch248
theorem pass249 : branch249.all c.good = true :=
  Fast.Guard.merge c branch246 branch248 pass246 pass248

def branch250 := branch245 ++ branch249
theorem pass250 : branch250.all c.good = true :=
  Fast.Guard.merge c branch245 branch249 pass245 pass249

def branch251 := batch255 ++ batch256
theorem pass251 : branch251.all c.good = true :=
  Fast.Guard.merge c batch255 batch256 price255 price256

def branch252 := batch258 ++ batch259
theorem pass252 : branch252.all c.good = true :=
  Fast.Guard.merge c batch258 batch259 price258 price259

def branch253 := batch257 ++ branch252
theorem pass253 : branch253.all c.good = true :=
  Fast.Guard.merge c batch257 branch252 price257 pass252

def branch254 := branch251 ++ branch253
theorem pass254 : branch254.all c.good = true :=
  Fast.Guard.merge c branch251 branch253 pass251 pass253

def branch255 := batch260 ++ batch261
theorem pass255 : branch255.all c.good = true :=
  Fast.Guard.merge c batch260 batch261 price260 price261

def branch256 := batch263 ++ batch264
theorem pass256 : branch256.all c.good = true :=
  Fast.Guard.merge c batch263 batch264 price263 price264

def branch257 := batch262 ++ branch256
theorem pass257 : branch257.all c.good = true :=
  Fast.Guard.merge c batch262 branch256 price262 pass256

def branch258 := branch255 ++ branch257
theorem pass258 : branch258.all c.good = true :=
  Fast.Guard.merge c branch255 branch257 pass255 pass257

def branch259 := branch254 ++ branch258
theorem pass259 : branch259.all c.good = true :=
  Fast.Guard.merge c branch254 branch258 pass254 pass258

def branch260 := branch250 ++ branch259
theorem pass260 : branch260.all c.good = true :=
  Fast.Guard.merge c branch250 branch259 pass250 pass259

def branch261 := branch242 ++ branch260
theorem pass261 : branch261.all c.good = true :=
  Fast.Guard.merge c branch242 branch260 pass242 pass260

def branch262 := batch265 ++ batch266
theorem pass262 : branch262.all c.good = true :=
  Fast.Guard.merge c batch265 batch266 price265 price266

def branch263 := batch267 ++ batch268
theorem pass263 : branch263.all c.good = true :=
  Fast.Guard.merge c batch267 batch268 price267 price268

def branch264 := branch262 ++ branch263
theorem pass264 : branch264.all c.good = true :=
  Fast.Guard.merge c branch262 branch263 pass262 pass263

def branch265 := batch269 ++ batch270
theorem pass265 : branch265.all c.good = true :=
  Fast.Guard.merge c batch269 batch270 price269 price270

def branch266 := batch272 ++ batch273
theorem pass266 : branch266.all c.good = true :=
  Fast.Guard.merge c batch272 batch273 price272 price273

def branch267 := batch271 ++ branch266
theorem pass267 : branch267.all c.good = true :=
  Fast.Guard.merge c batch271 branch266 price271 pass266

def branch268 := branch265 ++ branch267
theorem pass268 : branch268.all c.good = true :=
  Fast.Guard.merge c branch265 branch267 pass265 pass267

def branch269 := branch264 ++ branch268
theorem pass269 : branch269.all c.good = true :=
  Fast.Guard.merge c branch264 branch268 pass264 pass268

def branch270 := batch274 ++ batch275
theorem pass270 : branch270.all c.good = true :=
  Fast.Guard.merge c batch274 batch275 price274 price275

def branch271 := batch277 ++ batch278
theorem pass271 : branch271.all c.good = true :=
  Fast.Guard.merge c batch277 batch278 price277 price278

def branch272 := batch276 ++ branch271
theorem pass272 : branch272.all c.good = true :=
  Fast.Guard.merge c batch276 branch271 price276 pass271

def branch273 := branch270 ++ branch272
theorem pass273 : branch273.all c.good = true :=
  Fast.Guard.merge c branch270 branch272 pass270 pass272

def branch274 := batch279 ++ batch280
theorem pass274 : branch274.all c.good = true :=
  Fast.Guard.merge c batch279 batch280 price279 price280

def branch275 := batch282 ++ batch283
theorem pass275 : branch275.all c.good = true :=
  Fast.Guard.merge c batch282 batch283 price282 price283

def branch276 := batch281 ++ branch275
theorem pass276 : branch276.all c.good = true :=
  Fast.Guard.merge c batch281 branch275 price281 pass275

def branch277 := branch274 ++ branch276
theorem pass277 : branch277.all c.good = true :=
  Fast.Guard.merge c branch274 branch276 pass274 pass276

def branch278 := branch273 ++ branch277
theorem pass278 : branch278.all c.good = true :=
  Fast.Guard.merge c branch273 branch277 pass273 pass277

def branch279 := branch269 ++ branch278
theorem pass279 : branch279.all c.good = true :=
  Fast.Guard.merge c branch269 branch278 pass269 pass278

def branch280 := batch284 ++ batch285
theorem pass280 : branch280.all c.good = true :=
  Fast.Guard.merge c batch284 batch285 price284 price285

def branch281 := batch286 ++ batch287
theorem pass281 : branch281.all c.good = true :=
  Fast.Guard.merge c batch286 batch287 price286 price287

def branch282 := branch280 ++ branch281
theorem pass282 : branch282.all c.good = true :=
  Fast.Guard.merge c branch280 branch281 pass280 pass281

def branch283 := batch288 ++ batch289
theorem pass283 : branch283.all c.good = true :=
  Fast.Guard.merge c batch288 batch289 price288 price289

def branch284 := batch291 ++ batch292
theorem pass284 : branch284.all c.good = true :=
  Fast.Guard.merge c batch291 batch292 price291 price292

def branch285 := batch290 ++ branch284
theorem pass285 : branch285.all c.good = true :=
  Fast.Guard.merge c batch290 branch284 price290 pass284

def branch286 := branch283 ++ branch285
theorem pass286 : branch286.all c.good = true :=
  Fast.Guard.merge c branch283 branch285 pass283 pass285

def branch287 := branch282 ++ branch286
theorem pass287 : branch287.all c.good = true :=
  Fast.Guard.merge c branch282 branch286 pass282 pass286

def branch288 := batch293 ++ batch294
theorem pass288 : branch288.all c.good = true :=
  Fast.Guard.merge c batch293 batch294 price293 price294

def branch289 := batch296 ++ batch297
theorem pass289 : branch289.all c.good = true :=
  Fast.Guard.merge c batch296 batch297 price296 price297

def branch290 := batch295 ++ branch289
theorem pass290 : branch290.all c.good = true :=
  Fast.Guard.merge c batch295 branch289 price295 pass289

def branch291 := branch288 ++ branch290
theorem pass291 : branch291.all c.good = true :=
  Fast.Guard.merge c branch288 branch290 pass288 pass290

def branch292 := batch298 ++ batch299
theorem pass292 : branch292.all c.good = true :=
  Fast.Guard.merge c batch298 batch299 price298 price299

def branch293 := batch301 ++ batch302
theorem pass293 : branch293.all c.good = true :=
  Fast.Guard.merge c batch301 batch302 price301 price302

def branch294 := batch300 ++ branch293
theorem pass294 : branch294.all c.good = true :=
  Fast.Guard.merge c batch300 branch293 price300 pass293

def branch295 := branch292 ++ branch294
theorem pass295 : branch295.all c.good = true :=
  Fast.Guard.merge c branch292 branch294 pass292 pass294

def branch296 := branch291 ++ branch295
theorem pass296 : branch296.all c.good = true :=
  Fast.Guard.merge c branch291 branch295 pass291 pass295

def branch297 := branch287 ++ branch296
theorem pass297 : branch297.all c.good = true :=
  Fast.Guard.merge c branch287 branch296 pass287 pass296

def branch298 := branch279 ++ branch297
theorem pass298 : branch298.all c.good = true :=
  Fast.Guard.merge c branch279 branch297 pass279 pass297

def branch299 := branch261 ++ branch298
theorem pass299 : branch299.all c.good = true :=
  Fast.Guard.merge c branch261 branch298 pass261 pass298

def branch300 := branch224 ++ branch299
theorem pass300 : branch300.all c.good = true :=
  Fast.Guard.merge c branch224 branch299 pass224 pass299

def branch301 := branch149 ++ branch300
theorem pass301 : branch301.all c.good = true :=
  Fast.Guard.merge c branch149 branch300 pass149 pass300

def stream := branch301
theorem prices : stream.all c.good = true := pass301
theorem boxes : V34Batch.fast stream [V34Batch.initial] = true := by decide +kernel
theorem accepted : c.accepted stream = true := Fast.Guard.pass boxes prices
end T17.PilotE39
