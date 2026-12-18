import T17.MapWalkByList
import T17.RankFilteredKeys0
import T17.RankFilteredKeys1
import T17.RankFilteredKeys2
import T17.RankFilteredKeys3
import T17.RankFilteredKeys4
import T17.RankFilteredKeys5
import T17.RankFilteredKeys6

/-! Exact balanced index for the filtered reverse match targets. -/
noncomputable section
open T17.Screen5 T17.Rank.Filtered
namespace T17.Maps.Walk.Family
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option Elab.async false
def bank0 : Catalog :=
  (.leaf 0 D0.beforeBatch0)
theorem bank0_eq : bank0.packets = D0.before := rfl

def bank1 : Catalog :=
  (.leaf 189 D1.beforeBatch0)
theorem bank1_eq : bank1.packets = D1.before := rfl

def bank2 : Catalog :=
  (.fork 28216
    (.fork 12856
      (.leaf 5176 D2.beforeBatch0)
      (.fork 20536
        (.leaf 12856 D2.beforeBatch1)
        (.leaf 20536 D2.beforeBatch2)))
    (.fork 43576
      (.fork 35896
        (.leaf 28216 D2.beforeBatch3)
        (.leaf 35896 D2.beforeBatch4))
      (.fork 51256
        (.leaf 43576 D2.beforeBatch5)
        (.leaf 51256 D2.beforeBatch6))))

private theorem shape2 (b0 b1 b2 b3 b4 b5 b6 : List (ℕ × ℕ)) :
    Catalog.packets (.fork 28216
    (.fork 12856
      (.leaf 5176 b0)
      (.fork 20536
        (.leaf 12856 b1)
        (.leaf 20536 b2)))
    (.fork 43576
      (.fork 35896
        (.leaf 28216 b3)
        (.leaf 35896 b4))
      (.fork 51256
        (.leaf 43576 b5)
        (.leaf 51256 b6)))) =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 := by
  simp only [Catalog.packets,←List.append_assoc]

theorem bank2_eq : bank2.packets = D2.before :=
  shape2 D2.beforeBatch0 D2.beforeBatch1 D2.beforeBatch2 D2.beforeBatch3 D2.beforeBatch4 D2.beforeBatch5 D2.beforeBatch6
def bank3 : Catalog :=
  (.fork 172456
    (.fork 111016
      (.fork 80296
        (.fork 64936
          (.leaf 57256 D3.beforeBatch0)
          (.fork 72616
            (.leaf 64936 D3.beforeBatch1)
            (.leaf 72616 D3.beforeBatch2)))
        (.fork 95656
          (.fork 87976
            (.leaf 80296 D3.beforeBatch3)
            (.leaf 87976 D3.beforeBatch4))
          (.fork 103336
            (.leaf 95656 D3.beforeBatch5)
            (.leaf 103336 D3.beforeBatch6))))
      (.fork 141736
        (.fork 126376
          (.fork 118696
            (.leaf 111016 D3.beforeBatch7)
            (.leaf 118696 D3.beforeBatch8))
          (.fork 134056
            (.leaf 126376 D3.beforeBatch9)
            (.leaf 134056 D3.beforeBatch10)))
        (.fork 157096
          (.fork 149416
            (.leaf 141736 D3.beforeBatch11)
            (.leaf 149416 D3.beforeBatch12))
          (.fork 164776
            (.leaf 157096 D3.beforeBatch13)
            (.leaf 164776 D3.beforeBatch14)))))
    (.fork 233896
      (.fork 203176
        (.fork 187816
          (.fork 180136
            (.leaf 172456 D3.beforeBatch15)
            (.leaf 180136 D3.beforeBatch16))
          (.fork 195496
            (.leaf 187816 D3.beforeBatch17)
            (.leaf 195496 D3.beforeBatch18)))
        (.fork 218536
          (.fork 210856
            (.leaf 203176 D3.beforeBatch19)
            (.leaf 210856 D3.beforeBatch20))
          (.fork 226216
            (.leaf 218536 D3.beforeBatch21)
            (.leaf 226216 D3.beforeBatch22))))
      (.fork 264616
        (.fork 249256
          (.fork 241576
            (.leaf 233896 D3.beforeBatch23)
            (.leaf 241576 D3.beforeBatch24))
          (.fork 256936
            (.leaf 249256 D3.beforeBatch25)
            (.leaf 256936 D3.beforeBatch26)))
        (.fork 279976
          (.fork 272296
            (.leaf 264616 D3.beforeBatch27)
            (.leaf 272296 D3.beforeBatch28))
          (.fork 287656
            (.leaf 279976 D3.beforeBatch29)
            (.leaf 287656 D3.beforeBatch30))))))

private theorem shape3 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 : List (ℕ × ℕ)) :
    Catalog.packets (.fork 172456
    (.fork 111016
      (.fork 80296
        (.fork 64936
          (.leaf 57256 b0)
          (.fork 72616
            (.leaf 64936 b1)
            (.leaf 72616 b2)))
        (.fork 95656
          (.fork 87976
            (.leaf 80296 b3)
            (.leaf 87976 b4))
          (.fork 103336
            (.leaf 95656 b5)
            (.leaf 103336 b6))))
      (.fork 141736
        (.fork 126376
          (.fork 118696
            (.leaf 111016 b7)
            (.leaf 118696 b8))
          (.fork 134056
            (.leaf 126376 b9)
            (.leaf 134056 b10)))
        (.fork 157096
          (.fork 149416
            (.leaf 141736 b11)
            (.leaf 149416 b12))
          (.fork 164776
            (.leaf 157096 b13)
            (.leaf 164776 b14)))))
    (.fork 233896
      (.fork 203176
        (.fork 187816
          (.fork 180136
            (.leaf 172456 b15)
            (.leaf 180136 b16))
          (.fork 195496
            (.leaf 187816 b17)
            (.leaf 195496 b18)))
        (.fork 218536
          (.fork 210856
            (.leaf 203176 b19)
            (.leaf 210856 b20))
          (.fork 226216
            (.leaf 218536 b21)
            (.leaf 226216 b22))))
      (.fork 264616
        (.fork 249256
          (.fork 241576
            (.leaf 233896 b23)
            (.leaf 241576 b24))
          (.fork 256936
            (.leaf 249256 b25)
            (.leaf 256936 b26)))
        (.fork 279976
          (.fork 272296
            (.leaf 264616 b27)
            (.leaf 272296 b28))
          (.fork 287656
            (.leaf 279976 b29)
            (.leaf 287656 b30)))))) =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 := by
  simp only [Catalog.packets,←List.append_assoc]

theorem bank3_eq : bank3.packets = D3.before :=
  shape3 D3.beforeBatch0 D3.beforeBatch1 D3.beforeBatch2 D3.beforeBatch3 D3.beforeBatch4 D3.beforeBatch5 D3.beforeBatch6 D3.beforeBatch7 D3.beforeBatch8 D3.beforeBatch9 D3.beforeBatch10 D3.beforeBatch11 D3.beforeBatch12 D3.beforeBatch13 D3.beforeBatch14 D3.beforeBatch15 D3.beforeBatch16 D3.beforeBatch17 D3.beforeBatch18 D3.beforeBatch19 D3.beforeBatch20 D3.beforeBatch21 D3.beforeBatch22 D3.beforeBatch23 D3.beforeBatch24 D3.beforeBatch25 D3.beforeBatch26 D3.beforeBatch27 D3.beforeBatch28 D3.beforeBatch29 D3.beforeBatch30
def bank4 : Catalog :=
  (.fork 498002
    (.fork 390482
      (.fork 336722
        (.fork 313682
          (.fork 298322
            (.leaf 290642 D4.beforeBatch0)
            (.fork 306002
              (.leaf 298322 D4.beforeBatch1)
              (.leaf 306002 D4.beforeBatch2)))
          (.fork 321362
            (.leaf 313682 D4.beforeBatch3)
            (.fork 329042
              (.leaf 321362 D4.beforeBatch4)
              (.leaf 329042 D4.beforeBatch5))))
        (.fork 359762
          (.fork 344402
            (.leaf 336722 D4.beforeBatch6)
            (.fork 352082
              (.leaf 344402 D4.beforeBatch7)
              (.leaf 352082 D4.beforeBatch8)))
          (.fork 375122
            (.fork 367442
              (.leaf 359762 D4.beforeBatch9)
              (.leaf 367442 D4.beforeBatch10))
            (.fork 382802
              (.leaf 375122 D4.beforeBatch11)
              (.leaf 382802 D4.beforeBatch12)))))
      (.fork 444242
        (.fork 413522
          (.fork 398162
            (.leaf 390482 D4.beforeBatch13)
            (.fork 405842
              (.leaf 398162 D4.beforeBatch14)
              (.leaf 405842 D4.beforeBatch15)))
          (.fork 428882
            (.fork 421202
              (.leaf 413522 D4.beforeBatch16)
              (.leaf 421202 D4.beforeBatch17))
            (.fork 436562
              (.leaf 428882 D4.beforeBatch18)
              (.leaf 436562 D4.beforeBatch19))))
        (.fork 467282
          (.fork 451922
            (.leaf 444242 D4.beforeBatch20)
            (.fork 459602
              (.leaf 451922 D4.beforeBatch21)
              (.leaf 459602 D4.beforeBatch22)))
          (.fork 482642
            (.fork 474962
              (.leaf 467282 D4.beforeBatch23)
              (.leaf 474962 D4.beforeBatch24))
            (.fork 490322
              (.leaf 482642 D4.beforeBatch25)
              (.leaf 490322 D4.beforeBatch26))))))
    (.fork 605522
      (.fork 551762
        (.fork 521042
          (.fork 505682
            (.leaf 498002 D4.beforeBatch27)
            (.fork 513362
              (.leaf 505682 D4.beforeBatch28)
              (.leaf 513362 D4.beforeBatch29)))
          (.fork 536402
            (.fork 528722
              (.leaf 521042 D4.beforeBatch30)
              (.leaf 528722 D4.beforeBatch31))
            (.fork 544082
              (.leaf 536402 D4.beforeBatch32)
              (.leaf 544082 D4.beforeBatch33))))
        (.fork 574802
          (.fork 559442
            (.leaf 551762 D4.beforeBatch34)
            (.fork 567122
              (.leaf 559442 D4.beforeBatch35)
              (.leaf 567122 D4.beforeBatch36)))
          (.fork 590162
            (.fork 582482
              (.leaf 574802 D4.beforeBatch37)
              (.leaf 582482 D4.beforeBatch38))
            (.fork 597842
              (.leaf 590162 D4.beforeBatch39)
              (.leaf 597842 D4.beforeBatch40)))))
      (.fork 659282
        (.fork 628562
          (.fork 613202
            (.leaf 605522 D4.beforeBatch41)
            (.fork 620882
              (.leaf 613202 D4.beforeBatch42)
              (.leaf 620882 D4.beforeBatch43)))
          (.fork 643922
            (.fork 636242
              (.leaf 628562 D4.beforeBatch44)
              (.leaf 636242 D4.beforeBatch45))
            (.fork 651602
              (.leaf 643922 D4.beforeBatch46)
              (.leaf 651602 D4.beforeBatch47))))
        (.fork 682322
          (.fork 666962
            (.leaf 659282 D4.beforeBatch48)
            (.fork 674642
              (.leaf 666962 D4.beforeBatch49)
              (.leaf 674642 D4.beforeBatch50)))
          (.fork 697682
            (.fork 690002
              (.leaf 682322 D4.beforeBatch51)
              (.leaf 690002 D4.beforeBatch52))
            (.fork 705362
              (.leaf 697682 D4.beforeBatch53)
              (.leaf 705362 D4.beforeBatch54)))))))

private theorem shape4 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 : List (ℕ × ℕ)) :
    Catalog.packets (.fork 498002
    (.fork 390482
      (.fork 336722
        (.fork 313682
          (.fork 298322
            (.leaf 290642 b0)
            (.fork 306002
              (.leaf 298322 b1)
              (.leaf 306002 b2)))
          (.fork 321362
            (.leaf 313682 b3)
            (.fork 329042
              (.leaf 321362 b4)
              (.leaf 329042 b5))))
        (.fork 359762
          (.fork 344402
            (.leaf 336722 b6)
            (.fork 352082
              (.leaf 344402 b7)
              (.leaf 352082 b8)))
          (.fork 375122
            (.fork 367442
              (.leaf 359762 b9)
              (.leaf 367442 b10))
            (.fork 382802
              (.leaf 375122 b11)
              (.leaf 382802 b12)))))
      (.fork 444242
        (.fork 413522
          (.fork 398162
            (.leaf 390482 b13)
            (.fork 405842
              (.leaf 398162 b14)
              (.leaf 405842 b15)))
          (.fork 428882
            (.fork 421202
              (.leaf 413522 b16)
              (.leaf 421202 b17))
            (.fork 436562
              (.leaf 428882 b18)
              (.leaf 436562 b19))))
        (.fork 467282
          (.fork 451922
            (.leaf 444242 b20)
            (.fork 459602
              (.leaf 451922 b21)
              (.leaf 459602 b22)))
          (.fork 482642
            (.fork 474962
              (.leaf 467282 b23)
              (.leaf 474962 b24))
            (.fork 490322
              (.leaf 482642 b25)
              (.leaf 490322 b26))))))
    (.fork 605522
      (.fork 551762
        (.fork 521042
          (.fork 505682
            (.leaf 498002 b27)
            (.fork 513362
              (.leaf 505682 b28)
              (.leaf 513362 b29)))
          (.fork 536402
            (.fork 528722
              (.leaf 521042 b30)
              (.leaf 528722 b31))
            (.fork 544082
              (.leaf 536402 b32)
              (.leaf 544082 b33))))
        (.fork 574802
          (.fork 559442
            (.leaf 551762 b34)
            (.fork 567122
              (.leaf 559442 b35)
              (.leaf 567122 b36)))
          (.fork 590162
            (.fork 582482
              (.leaf 574802 b37)
              (.leaf 582482 b38))
            (.fork 597842
              (.leaf 590162 b39)
              (.leaf 597842 b40)))))
      (.fork 659282
        (.fork 628562
          (.fork 613202
            (.leaf 605522 b41)
            (.fork 620882
              (.leaf 613202 b42)
              (.leaf 620882 b43)))
          (.fork 643922
            (.fork 636242
              (.leaf 628562 b44)
              (.leaf 636242 b45))
            (.fork 651602
              (.leaf 643922 b46)
              (.leaf 651602 b47))))
        (.fork 682322
          (.fork 666962
            (.leaf 659282 b48)
            (.fork 674642
              (.leaf 666962 b49)
              (.leaf 674642 b50)))
          (.fork 697682
            (.fork 690002
              (.leaf 682322 b51)
              (.leaf 690002 b52))
            (.fork 705362
              (.leaf 697682 b53)
              (.leaf 705362 b54))))))) =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 := by
  simp only [Catalog.packets,←List.append_assoc]

theorem bank4_eq : bank4.packets = D4.before :=
  shape4 D4.beforeBatch0 D4.beforeBatch1 D4.beforeBatch2 D4.beforeBatch3 D4.beforeBatch4 D4.beforeBatch5 D4.beforeBatch6 D4.beforeBatch7 D4.beforeBatch8 D4.beforeBatch9 D4.beforeBatch10 D4.beforeBatch11 D4.beforeBatch12 D4.beforeBatch13 D4.beforeBatch14 D4.beforeBatch15 D4.beforeBatch16 D4.beforeBatch17 D4.beforeBatch18 D4.beforeBatch19 D4.beforeBatch20 D4.beforeBatch21 D4.beforeBatch22 D4.beforeBatch23 D4.beforeBatch24 D4.beforeBatch25 D4.beforeBatch26 D4.beforeBatch27 D4.beforeBatch28 D4.beforeBatch29 D4.beforeBatch30 D4.beforeBatch31 D4.beforeBatch32 D4.beforeBatch33 D4.beforeBatch34 D4.beforeBatch35 D4.beforeBatch36 D4.beforeBatch37 D4.beforeBatch38 D4.beforeBatch39 D4.beforeBatch40 D4.beforeBatch41 D4.beforeBatch42 D4.beforeBatch43 D4.beforeBatch44 D4.beforeBatch45 D4.beforeBatch46 D4.beforeBatch47 D4.beforeBatch48 D4.beforeBatch49 D4.beforeBatch50 D4.beforeBatch51 D4.beforeBatch52 D4.beforeBatch53 D4.beforeBatch54
def bank5 : Catalog :=
  (.fork 852362
    (.fork 775562
      (.fork 737162
        (.fork 721802
          (.fork 714122
            (.leaf 706442 D5.beforeBatch0)
            (.leaf 714122 D5.beforeBatch1))
          (.fork 729482
            (.leaf 721802 D5.beforeBatch2)
            (.leaf 729482 D5.beforeBatch3)))
        (.fork 752522
          (.fork 744842
            (.leaf 737162 D5.beforeBatch4)
            (.leaf 744842 D5.beforeBatch5))
          (.fork 760202
            (.leaf 752522 D5.beforeBatch6)
            (.fork 767882
              (.leaf 760202 D5.beforeBatch7)
              (.leaf 767882 D5.beforeBatch8)))))
      (.fork 813962
        (.fork 790922
          (.fork 783242
            (.leaf 775562 D5.beforeBatch9)
            (.leaf 783242 D5.beforeBatch10))
          (.fork 798602
            (.leaf 790922 D5.beforeBatch11)
            (.fork 806282
              (.leaf 798602 D5.beforeBatch12)
              (.leaf 806282 D5.beforeBatch13))))
        (.fork 829322
          (.fork 821642
            (.leaf 813962 D5.beforeBatch14)
            (.leaf 821642 D5.beforeBatch15))
          (.fork 837002
            (.leaf 829322 D5.beforeBatch16)
            (.fork 844682
              (.leaf 837002 D5.beforeBatch17)
              (.leaf 844682 D5.beforeBatch18))))))
    (.fork 921482
      (.fork 883082
        (.fork 867722
          (.fork 860042
            (.leaf 852362 D5.beforeBatch19)
            (.leaf 860042 D5.beforeBatch20))
          (.fork 875402
            (.leaf 867722 D5.beforeBatch21)
            (.leaf 875402 D5.beforeBatch22)))
        (.fork 898442
          (.fork 890762
            (.leaf 883082 D5.beforeBatch23)
            (.leaf 890762 D5.beforeBatch24))
          (.fork 906122
            (.leaf 898442 D5.beforeBatch25)
            (.fork 913802
              (.leaf 906122 D5.beforeBatch26)
              (.leaf 913802 D5.beforeBatch27)))))
      (.fork 959882
        (.fork 936842
          (.fork 929162
            (.leaf 921482 D5.beforeBatch28)
            (.leaf 929162 D5.beforeBatch29))
          (.fork 944522
            (.leaf 936842 D5.beforeBatch30)
            (.fork 952202
              (.leaf 944522 D5.beforeBatch31)
              (.leaf 952202 D5.beforeBatch32))))
        (.fork 975242
          (.fork 967562
            (.leaf 959882 D5.beforeBatch33)
            (.leaf 967562 D5.beforeBatch34))
          (.fork 982922
            (.leaf 975242 D5.beforeBatch35)
            (.fork 990602
              (.leaf 982922 D5.beforeBatch36)
              (.leaf 990602 D5.beforeBatch37)))))))

private theorem shape5 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 : List (ℕ × ℕ)) :
    Catalog.packets (.fork 852362
    (.fork 775562
      (.fork 737162
        (.fork 721802
          (.fork 714122
            (.leaf 706442 b0)
            (.leaf 714122 b1))
          (.fork 729482
            (.leaf 721802 b2)
            (.leaf 729482 b3)))
        (.fork 752522
          (.fork 744842
            (.leaf 737162 b4)
            (.leaf 744842 b5))
          (.fork 760202
            (.leaf 752522 b6)
            (.fork 767882
              (.leaf 760202 b7)
              (.leaf 767882 b8)))))
      (.fork 813962
        (.fork 790922
          (.fork 783242
            (.leaf 775562 b9)
            (.leaf 783242 b10))
          (.fork 798602
            (.leaf 790922 b11)
            (.fork 806282
              (.leaf 798602 b12)
              (.leaf 806282 b13))))
        (.fork 829322
          (.fork 821642
            (.leaf 813962 b14)
            (.leaf 821642 b15))
          (.fork 837002
            (.leaf 829322 b16)
            (.fork 844682
              (.leaf 837002 b17)
              (.leaf 844682 b18))))))
    (.fork 921482
      (.fork 883082
        (.fork 867722
          (.fork 860042
            (.leaf 852362 b19)
            (.leaf 860042 b20))
          (.fork 875402
            (.leaf 867722 b21)
            (.leaf 875402 b22)))
        (.fork 898442
          (.fork 890762
            (.leaf 883082 b23)
            (.leaf 890762 b24))
          (.fork 906122
            (.leaf 898442 b25)
            (.fork 913802
              (.leaf 906122 b26)
              (.leaf 913802 b27)))))
      (.fork 959882
        (.fork 936842
          (.fork 929162
            (.leaf 921482 b28)
            (.leaf 929162 b29))
          (.fork 944522
            (.leaf 936842 b30)
            (.fork 952202
              (.leaf 944522 b31)
              (.leaf 952202 b32))))
        (.fork 975242
          (.fork 967562
            (.leaf 959882 b33)
            (.leaf 967562 b34))
          (.fork 982922
            (.leaf 975242 b35)
            (.fork 990602
              (.leaf 982922 b36)
              (.leaf 990602 b37))))))) =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 := by
  simp only [Catalog.packets,←List.append_assoc]

theorem bank5_eq : bank5.packets = D5.before :=
  shape5 D5.beforeBatch0 D5.beforeBatch1 D5.beforeBatch2 D5.beforeBatch3 D5.beforeBatch4 D5.beforeBatch5 D5.beforeBatch6 D5.beforeBatch7 D5.beforeBatch8 D5.beforeBatch9 D5.beforeBatch10 D5.beforeBatch11 D5.beforeBatch12 D5.beforeBatch13 D5.beforeBatch14 D5.beforeBatch15 D5.beforeBatch16 D5.beforeBatch17 D5.beforeBatch18 D5.beforeBatch19 D5.beforeBatch20 D5.beforeBatch21 D5.beforeBatch22 D5.beforeBatch23 D5.beforeBatch24 D5.beforeBatch25 D5.beforeBatch26 D5.beforeBatch27 D5.beforeBatch28 D5.beforeBatch29 D5.beforeBatch30 D5.beforeBatch31 D5.beforeBatch32 D5.beforeBatch33 D5.beforeBatch34 D5.beforeBatch35 D5.beforeBatch36 D5.beforeBatch37
def bank6 : Catalog :=
  (.fork 1022715
    (.fork 1007355
      (.fork 999675
        (.leaf 991995 D6.beforeBatch0)
        (.leaf 999675 D6.beforeBatch1))
      (.fork 1015035
        (.leaf 1007355 D6.beforeBatch2)
        (.leaf 1015035 D6.beforeBatch3)))
    (.fork 1038075
      (.fork 1030395
        (.leaf 1022715 D6.beforeBatch4)
        (.leaf 1030395 D6.beforeBatch5))
      (.fork 1045755
        (.leaf 1038075 D6.beforeBatch6)
        (.leaf 1045755 D6.beforeBatch7))))

private theorem shape6 (b0 b1 b2 b3 b4 b5 b6 b7 : List (ℕ × ℕ)) :
    Catalog.packets (.fork 1022715
    (.fork 1007355
      (.fork 999675
        (.leaf 991995 b0)
        (.leaf 999675 b1))
      (.fork 1015035
        (.leaf 1007355 b2)
        (.leaf 1015035 b3)))
    (.fork 1038075
      (.fork 1030395
        (.leaf 1022715 b4)
        (.leaf 1030395 b5))
      (.fork 1045755
        (.leaf 1038075 b6)
        (.leaf 1045755 b7)))) =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 := by
  simp only [Catalog.packets,←List.append_assoc]

theorem bank6_eq : bank6.packets = D6.before :=
  shape6 D6.beforeBatch0 D6.beforeBatch1 D6.beforeBatch2 D6.beforeBatch3 D6.beforeBatch4 D6.beforeBatch5 D6.beforeBatch6 D6.beforeBatch7
def familyIndex : Catalog :=
  (.fork 57256
    (.fork 189
      bank0
      (.fork 5176
        bank1
        bank2))
    (.fork 706442
      (.fork 290642
        bank3
        bank4)
      (.fork 991995
        bank5
        bank6)))
def familyKeys : List Graph := keysOf familyIndex.packets
theorem familyKeys_eq : familyKeys =
    keysOf D0.before ++
    keysOf D1.before ++
    keysOf D2.before ++
    keysOf D3.before ++
    keysOf D4.before ++
    keysOf D5.before ++
    keysOf D6.before := by
  simp only [familyKeys, familyIndex, Catalog.packets, bank0_eq, bank1_eq, bank2_eq, bank3_eq,
    bank4_eq, bank5_eq, bank6_eq, keys_append, List.append_assoc]
theorem familyKeys_length : familyKeys.length = 1050193 := by
  simp only [familyKeys_eq,List.length_append,keys_length,
    D0.before_size,D1.before_size,D2.before_size,D3.before_size,D4.before_size,
    D5.before_size,D6.before_size]

end T17.Maps.Walk.Family
#print axioms T17.Maps.Walk.Family.familyKeys_eq
#print axioms T17.Maps.Walk.Family.familyKeys_length
