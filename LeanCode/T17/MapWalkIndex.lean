import T17.MapWalkCatalog
/-! A balanced index over every original block, verified against allFront. -/
noncomputable section
open T17.Screen5
namespace T17.Maps.Walk

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option Elab.async false

def index0 : Catalog :=
  (.leaf 0 Keys0.beforeBatch0)
theorem index0_eq : index0.packets = Keys0.before := rfl

def index1 : Catalog :=
  (.leaf 193 Keys1.beforeBatch0)
theorem index1_eq : index1.packets = Keys1.before := rfl

def index2 : Catalog :=
  (.fork 44093
    (.fork 21053
      (.fork 13373
        (.leaf 5693 Keys2.beforeBatch0)
        (.leaf 13373 Keys2.beforeBatch1))
      (.fork 28733
        (.leaf 21053 Keys2.beforeBatch2)
        (.fork 36413
          (.leaf 28733 Keys2.beforeBatch3)
          (.leaf 36413 Keys2.beforeBatch4))))
    (.fork 59453
      (.fork 51773
        (.leaf 44093 Keys2.beforeBatch5)
        (.leaf 51773 Keys2.beforeBatch6))
      (.fork 67133
        (.leaf 59453 Keys2.beforeBatch7)
        (.fork 74813
          (.leaf 67133 Keys2.beforeBatch8)
          (.leaf 74813 Keys2.beforeBatch9)))))

private theorem shape2 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : List (ℕ × ℕ)) :
    Catalog.packets (.fork 44093
   (.fork 21053
     (.fork 13373
       (.leaf 5693 b0)
       (.leaf 13373 b1))
     (.fork 28733
       (.leaf 21053 b2)
       (.fork 36413
         (.leaf 28733 b3)
         (.leaf 36413 b4))))
   (.fork 59453
     (.fork 51773
       (.leaf 44093 b5)
       (.leaf 51773 b6))
     (.fork 67133
       (.leaf 59453 b7)
       (.fork 74813
         (.leaf 67133 b8)
         (.leaf 74813 b9))))) =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 := by
  simp only [Catalog.packets,←List.append_assoc]

theorem index2_eq : index2.packets = Keys2.before :=
  shape2 Keys2.beforeBatch0 Keys2.beforeBatch1 Keys2.beforeBatch2 Keys2.beforeBatch3 Keys2.beforeBatch4 Keys2.beforeBatch5 Keys2.beforeBatch6 Keys2.beforeBatch7 Keys2.beforeBatch8 Keys2.beforeBatch9

def index3 : Catalog :=
  (.fork 268519
    (.fork 168679
      (.fork 122599
        (.fork 99559
          (.fork 84199
            (.leaf 76519 Keys3.beforeBatch0)
            (.fork 91879
              (.leaf 84199 Keys3.beforeBatch1)
              (.leaf 91879 Keys3.beforeBatch2)))
          (.fork 107239
            (.leaf 99559 Keys3.beforeBatch3)
            (.fork 114919
              (.leaf 107239 Keys3.beforeBatch4)
              (.leaf 114919 Keys3.beforeBatch5))))
        (.fork 145639
          (.fork 130279
            (.leaf 122599 Keys3.beforeBatch6)
            (.fork 137959
              (.leaf 130279 Keys3.beforeBatch7)
              (.leaf 137959 Keys3.beforeBatch8)))
          (.fork 153319
            (.leaf 145639 Keys3.beforeBatch9)
            (.fork 160999
              (.leaf 153319 Keys3.beforeBatch10)
              (.leaf 160999 Keys3.beforeBatch11)))))
      (.fork 214759
        (.fork 191719
          (.fork 176359
            (.leaf 168679 Keys3.beforeBatch12)
            (.fork 184039
              (.leaf 176359 Keys3.beforeBatch13)
              (.leaf 184039 Keys3.beforeBatch14)))
          (.fork 199399
            (.leaf 191719 Keys3.beforeBatch15)
            (.fork 207079
              (.leaf 199399 Keys3.beforeBatch16)
              (.leaf 207079 Keys3.beforeBatch17))))
        (.fork 237799
          (.fork 222439
            (.leaf 214759 Keys3.beforeBatch18)
            (.fork 230119
              (.leaf 222439 Keys3.beforeBatch19)
              (.leaf 230119 Keys3.beforeBatch20)))
          (.fork 253159
            (.fork 245479
              (.leaf 237799 Keys3.beforeBatch21)
              (.leaf 245479 Keys3.beforeBatch22))
            (.fork 260839
              (.leaf 253159 Keys3.beforeBatch23)
              (.leaf 260839 Keys3.beforeBatch24))))))
    (.fork 368359
      (.fork 314599
        (.fork 291559
          (.fork 276199
            (.leaf 268519 Keys3.beforeBatch25)
            (.fork 283879
              (.leaf 276199 Keys3.beforeBatch26)
              (.leaf 283879 Keys3.beforeBatch27)))
          (.fork 299239
            (.leaf 291559 Keys3.beforeBatch28)
            (.fork 306919
              (.leaf 299239 Keys3.beforeBatch29)
              (.leaf 306919 Keys3.beforeBatch30))))
        (.fork 337639
          (.fork 322279
            (.leaf 314599 Keys3.beforeBatch31)
            (.fork 329959
              (.leaf 322279 Keys3.beforeBatch32)
              (.leaf 329959 Keys3.beforeBatch33)))
          (.fork 352999
            (.fork 345319
              (.leaf 337639 Keys3.beforeBatch34)
              (.leaf 345319 Keys3.beforeBatch35))
            (.fork 360679
              (.leaf 352999 Keys3.beforeBatch36)
              (.leaf 360679 Keys3.beforeBatch37)))))
      (.fork 414439
        (.fork 391399
          (.fork 376039
            (.leaf 368359 Keys3.beforeBatch38)
            (.fork 383719
              (.leaf 376039 Keys3.beforeBatch39)
              (.leaf 383719 Keys3.beforeBatch40)))
          (.fork 399079
            (.leaf 391399 Keys3.beforeBatch41)
            (.fork 406759
              (.leaf 399079 Keys3.beforeBatch42)
              (.leaf 406759 Keys3.beforeBatch43))))
        (.fork 437479
          (.fork 422119
            (.leaf 414439 Keys3.beforeBatch44)
            (.fork 429799
              (.leaf 422119 Keys3.beforeBatch45)
              (.leaf 429799 Keys3.beforeBatch46)))
          (.fork 452839
            (.fork 445159
              (.leaf 437479 Keys3.beforeBatch47)
              (.leaf 445159 Keys3.beforeBatch48))
            (.fork 460519
              (.leaf 452839 Keys3.beforeBatch49)
              (.leaf 460519 Keys3.beforeBatch50)))))))

private theorem shape3 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 : List (ℕ × ℕ)) :
    Catalog.packets (.fork 268519
   (.fork 168679
     (.fork 122599
       (.fork 99559
         (.fork 84199
           (.leaf 76519 b0)
           (.fork 91879
             (.leaf 84199 b1)
             (.leaf 91879 b2)))
         (.fork 107239
           (.leaf 99559 b3)
           (.fork 114919
             (.leaf 107239 b4)
             (.leaf 114919 b5))))
       (.fork 145639
         (.fork 130279
           (.leaf 122599 b6)
           (.fork 137959
             (.leaf 130279 b7)
             (.leaf 137959 b8)))
         (.fork 153319
           (.leaf 145639 b9)
           (.fork 160999
             (.leaf 153319 b10)
             (.leaf 160999 b11)))))
     (.fork 214759
       (.fork 191719
         (.fork 176359
           (.leaf 168679 b12)
           (.fork 184039
             (.leaf 176359 b13)
             (.leaf 184039 b14)))
         (.fork 199399
           (.leaf 191719 b15)
           (.fork 207079
             (.leaf 199399 b16)
             (.leaf 207079 b17))))
       (.fork 237799
         (.fork 222439
           (.leaf 214759 b18)
           (.fork 230119
             (.leaf 222439 b19)
             (.leaf 230119 b20)))
         (.fork 253159
           (.fork 245479
             (.leaf 237799 b21)
             (.leaf 245479 b22))
           (.fork 260839
             (.leaf 253159 b23)
             (.leaf 260839 b24))))))
   (.fork 368359
     (.fork 314599
       (.fork 291559
         (.fork 276199
           (.leaf 268519 b25)
           (.fork 283879
             (.leaf 276199 b26)
             (.leaf 283879 b27)))
         (.fork 299239
           (.leaf 291559 b28)
           (.fork 306919
             (.leaf 299239 b29)
             (.leaf 306919 b30))))
       (.fork 337639
         (.fork 322279
           (.leaf 314599 b31)
           (.fork 329959
             (.leaf 322279 b32)
             (.leaf 329959 b33)))
         (.fork 352999
           (.fork 345319
             (.leaf 337639 b34)
             (.leaf 345319 b35))
           (.fork 360679
             (.leaf 352999 b36)
             (.leaf 360679 b37)))))
     (.fork 414439
       (.fork 391399
         (.fork 376039
           (.leaf 368359 b38)
           (.fork 383719
             (.leaf 376039 b39)
             (.leaf 383719 b40)))
         (.fork 399079
           (.leaf 391399 b41)
           (.fork 406759
             (.leaf 399079 b42)
             (.leaf 406759 b43))))
       (.fork 437479
         (.fork 422119
           (.leaf 414439 b44)
           (.fork 429799
             (.leaf 422119 b45)
             (.leaf 429799 b46)))
         (.fork 452839
           (.fork 445159
             (.leaf 437479 b47)
             (.leaf 445159 b48))
           (.fork 460519
             (.leaf 452839 b49)
             (.leaf 460519 b50))))))) =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 := by
  simp only [Catalog.packets,←List.append_assoc]

theorem index3_eq : index3.packets = Keys3.before :=
  shape3 Keys3.beforeBatch0 Keys3.beforeBatch1 Keys3.beforeBatch2 Keys3.beforeBatch3 Keys3.beforeBatch4 Keys3.beforeBatch5 Keys3.beforeBatch6 Keys3.beforeBatch7 Keys3.beforeBatch8 Keys3.beforeBatch9 Keys3.beforeBatch10 Keys3.beforeBatch11 Keys3.beforeBatch12 Keys3.beforeBatch13 Keys3.beforeBatch14 Keys3.beforeBatch15 Keys3.beforeBatch16 Keys3.beforeBatch17 Keys3.beforeBatch18 Keys3.beforeBatch19 Keys3.beforeBatch20 Keys3.beforeBatch21 Keys3.beforeBatch22 Keys3.beforeBatch23 Keys3.beforeBatch24 Keys3.beforeBatch25 Keys3.beforeBatch26 Keys3.beforeBatch27 Keys3.beforeBatch28 Keys3.beforeBatch29 Keys3.beforeBatch30 Keys3.beforeBatch31 Keys3.beforeBatch32 Keys3.beforeBatch33 Keys3.beforeBatch34 Keys3.beforeBatch35 Keys3.beforeBatch36 Keys3.beforeBatch37 Keys3.beforeBatch38 Keys3.beforeBatch39 Keys3.beforeBatch40 Keys3.beforeBatch41 Keys3.beforeBatch42 Keys3.beforeBatch43 Keys3.beforeBatch44 Keys3.beforeBatch45 Keys3.beforeBatch46 Keys3.beforeBatch47 Keys3.beforeBatch48 Keys3.beforeBatch49 Keys3.beforeBatch50

def index4 : Catalog :=
  (.fork 908755
    (.fork 686035
      (.fork 570835
        (.fork 517075
          (.fork 486355
            (.fork 470995
              (.leaf 463315 Keys4.beforeBatch0)
              (.fork 478675
                (.leaf 470995 Keys4.beforeBatch1)
                (.leaf 478675 Keys4.beforeBatch2)))
            (.fork 501715
              (.fork 494035
                (.leaf 486355 Keys4.beforeBatch3)
                (.leaf 494035 Keys4.beforeBatch4))
              (.fork 509395
                (.leaf 501715 Keys4.beforeBatch5)
                (.leaf 509395 Keys4.beforeBatch6))))
          (.fork 540115
            (.fork 524755
              (.leaf 517075 Keys4.beforeBatch7)
              (.fork 532435
                (.leaf 524755 Keys4.beforeBatch8)
                (.leaf 532435 Keys4.beforeBatch9)))
            (.fork 555475
              (.fork 547795
                (.leaf 540115 Keys4.beforeBatch10)
                (.leaf 547795 Keys4.beforeBatch11))
              (.fork 563155
                (.leaf 555475 Keys4.beforeBatch12)
                (.leaf 563155 Keys4.beforeBatch13)))))
        (.fork 624595
          (.fork 593875
            (.fork 578515
              (.leaf 570835 Keys4.beforeBatch14)
              (.fork 586195
                (.leaf 578515 Keys4.beforeBatch15)
                (.leaf 586195 Keys4.beforeBatch16)))
            (.fork 609235
              (.fork 601555
                (.leaf 593875 Keys4.beforeBatch17)
                (.leaf 601555 Keys4.beforeBatch18))
              (.fork 616915
                (.leaf 609235 Keys4.beforeBatch19)
                (.leaf 616915 Keys4.beforeBatch20))))
          (.fork 655315
            (.fork 639955
              (.fork 632275
                (.leaf 624595 Keys4.beforeBatch21)
                (.leaf 632275 Keys4.beforeBatch22))
              (.fork 647635
                (.leaf 639955 Keys4.beforeBatch23)
                (.leaf 647635 Keys4.beforeBatch24)))
            (.fork 670675
              (.fork 662995
                (.leaf 655315 Keys4.beforeBatch25)
                (.leaf 662995 Keys4.beforeBatch26))
              (.fork 678355
                (.leaf 670675 Keys4.beforeBatch27)
                (.leaf 678355 Keys4.beforeBatch28))))))
      (.fork 793555
        (.fork 739795
          (.fork 709075
            (.fork 693715
              (.leaf 686035 Keys4.beforeBatch29)
              (.fork 701395
                (.leaf 693715 Keys4.beforeBatch30)
                (.leaf 701395 Keys4.beforeBatch31)))
            (.fork 724435
              (.fork 716755
                (.leaf 709075 Keys4.beforeBatch32)
                (.leaf 716755 Keys4.beforeBatch33))
              (.fork 732115
                (.leaf 724435 Keys4.beforeBatch34)
                (.leaf 732115 Keys4.beforeBatch35))))
          (.fork 762835
            (.fork 747475
              (.leaf 739795 Keys4.beforeBatch36)
              (.fork 755155
                (.leaf 747475 Keys4.beforeBatch37)
                (.leaf 755155 Keys4.beforeBatch38)))
            (.fork 778195
              (.fork 770515
                (.leaf 762835 Keys4.beforeBatch39)
                (.leaf 770515 Keys4.beforeBatch40))
              (.fork 785875
                (.leaf 778195 Keys4.beforeBatch41)
                (.leaf 785875 Keys4.beforeBatch42)))))
        (.fork 847315
          (.fork 816595
            (.fork 801235
              (.leaf 793555 Keys4.beforeBatch43)
              (.fork 808915
                (.leaf 801235 Keys4.beforeBatch44)
                (.leaf 808915 Keys4.beforeBatch45)))
            (.fork 831955
              (.fork 824275
                (.leaf 816595 Keys4.beforeBatch46)
                (.leaf 824275 Keys4.beforeBatch47))
              (.fork 839635
                (.leaf 831955 Keys4.beforeBatch48)
                (.leaf 839635 Keys4.beforeBatch49))))
          (.fork 878035
            (.fork 862675
              (.fork 854995
                (.leaf 847315 Keys4.beforeBatch50)
                (.leaf 854995 Keys4.beforeBatch51))
              (.fork 870355
                (.leaf 862675 Keys4.beforeBatch52)
                (.leaf 870355 Keys4.beforeBatch53)))
            (.fork 893395
              (.fork 885715
                (.leaf 878035 Keys4.beforeBatch54)
                (.leaf 885715 Keys4.beforeBatch55))
              (.fork 901075
                (.leaf 893395 Keys4.beforeBatch56)
                (.leaf 901075 Keys4.beforeBatch57)))))))
    (.fork 1131475
      (.fork 1016275
        (.fork 962515
          (.fork 931795
            (.fork 916435
              (.leaf 908755 Keys4.beforeBatch58)
              (.fork 924115
                (.leaf 916435 Keys4.beforeBatch59)
                (.leaf 924115 Keys4.beforeBatch60)))
            (.fork 947155
              (.fork 939475
                (.leaf 931795 Keys4.beforeBatch61)
                (.leaf 939475 Keys4.beforeBatch62))
              (.fork 954835
                (.leaf 947155 Keys4.beforeBatch63)
                (.leaf 954835 Keys4.beforeBatch64))))
          (.fork 985555
            (.fork 970195
              (.leaf 962515 Keys4.beforeBatch65)
              (.fork 977875
                (.leaf 970195 Keys4.beforeBatch66)
                (.leaf 977875 Keys4.beforeBatch67)))
            (.fork 1000915
              (.fork 993235
                (.leaf 985555 Keys4.beforeBatch68)
                (.leaf 993235 Keys4.beforeBatch69))
              (.fork 1008595
                (.leaf 1000915 Keys4.beforeBatch70)
                (.leaf 1008595 Keys4.beforeBatch71)))))
        (.fork 1070035
          (.fork 1039315
            (.fork 1023955
              (.leaf 1016275 Keys4.beforeBatch72)
              (.fork 1031635
                (.leaf 1023955 Keys4.beforeBatch73)
                (.leaf 1031635 Keys4.beforeBatch74)))
            (.fork 1054675
              (.fork 1046995
                (.leaf 1039315 Keys4.beforeBatch75)
                (.leaf 1046995 Keys4.beforeBatch76))
              (.fork 1062355
                (.leaf 1054675 Keys4.beforeBatch77)
                (.leaf 1062355 Keys4.beforeBatch78))))
          (.fork 1100755
            (.fork 1085395
              (.fork 1077715
                (.leaf 1070035 Keys4.beforeBatch79)
                (.leaf 1077715 Keys4.beforeBatch80))
              (.fork 1093075
                (.leaf 1085395 Keys4.beforeBatch81)
                (.leaf 1093075 Keys4.beforeBatch82)))
            (.fork 1116115
              (.fork 1108435
                (.leaf 1100755 Keys4.beforeBatch83)
                (.leaf 1108435 Keys4.beforeBatch84))
              (.fork 1123795
                (.leaf 1116115 Keys4.beforeBatch85)
                (.leaf 1123795 Keys4.beforeBatch86))))))
      (.fork 1246675
        (.fork 1185235
          (.fork 1154515
            (.fork 1139155
              (.leaf 1131475 Keys4.beforeBatch87)
              (.fork 1146835
                (.leaf 1139155 Keys4.beforeBatch88)
                (.leaf 1146835 Keys4.beforeBatch89)))
            (.fork 1169875
              (.fork 1162195
                (.leaf 1154515 Keys4.beforeBatch90)
                (.leaf 1162195 Keys4.beforeBatch91))
              (.fork 1177555
                (.leaf 1169875 Keys4.beforeBatch92)
                (.leaf 1177555 Keys4.beforeBatch93))))
          (.fork 1215955
            (.fork 1200595
              (.fork 1192915
                (.leaf 1185235 Keys4.beforeBatch94)
                (.leaf 1192915 Keys4.beforeBatch95))
              (.fork 1208275
                (.leaf 1200595 Keys4.beforeBatch96)
                (.leaf 1208275 Keys4.beforeBatch97)))
            (.fork 1231315
              (.fork 1223635
                (.leaf 1215955 Keys4.beforeBatch98)
                (.leaf 1223635 Keys4.beforeBatch99))
              (.fork 1238995
                (.leaf 1231315 Keys4.beforeBatch100)
                (.leaf 1238995 Keys4.beforeBatch101)))))
        (.fork 1300435
          (.fork 1269715
            (.fork 1254355
              (.leaf 1246675 Keys4.beforeBatch102)
              (.fork 1262035
                (.leaf 1254355 Keys4.beforeBatch103)
                (.leaf 1262035 Keys4.beforeBatch104)))
            (.fork 1285075
              (.fork 1277395
                (.leaf 1269715 Keys4.beforeBatch105)
                (.leaf 1277395 Keys4.beforeBatch106))
              (.fork 1292755
                (.leaf 1285075 Keys4.beforeBatch107)
                (.leaf 1292755 Keys4.beforeBatch108))))
          (.fork 1331155
            (.fork 1315795
              (.fork 1308115
                (.leaf 1300435 Keys4.beforeBatch109)
                (.leaf 1308115 Keys4.beforeBatch110))
              (.fork 1323475
                (.leaf 1315795 Keys4.beforeBatch111)
                (.leaf 1323475 Keys4.beforeBatch112)))
            (.fork 1346515
              (.fork 1338835
                (.leaf 1331155 Keys4.beforeBatch113)
                (.leaf 1338835 Keys4.beforeBatch114))
              (.fork 1354195
                (.leaf 1346515 Keys4.beforeBatch115)
                (.leaf 1354195 Keys4.beforeBatch116))))))))

private theorem shape4 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 b64 b65 b66 b67 b68 b69 b70 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b81 b82 b83 b84 b85 b86 b87 b88 b89 b90 b91 b92 b93 b94 b95 b96 b97 b98 b99 b100 b101 b102 b103 b104 b105 b106 b107 b108 b109 b110 b111 b112 b113 b114 b115 b116 : List (ℕ × ℕ)) :
    Catalog.packets (.fork 908755
   (.fork 686035
     (.fork 570835
       (.fork 517075
         (.fork 486355
           (.fork 470995
             (.leaf 463315 b0)
             (.fork 478675
               (.leaf 470995 b1)
               (.leaf 478675 b2)))
           (.fork 501715
             (.fork 494035
               (.leaf 486355 b3)
               (.leaf 494035 b4))
             (.fork 509395
               (.leaf 501715 b5)
               (.leaf 509395 b6))))
         (.fork 540115
           (.fork 524755
             (.leaf 517075 b7)
             (.fork 532435
               (.leaf 524755 b8)
               (.leaf 532435 b9)))
           (.fork 555475
             (.fork 547795
               (.leaf 540115 b10)
               (.leaf 547795 b11))
             (.fork 563155
               (.leaf 555475 b12)
               (.leaf 563155 b13)))))
       (.fork 624595
         (.fork 593875
           (.fork 578515
             (.leaf 570835 b14)
             (.fork 586195
               (.leaf 578515 b15)
               (.leaf 586195 b16)))
           (.fork 609235
             (.fork 601555
               (.leaf 593875 b17)
               (.leaf 601555 b18))
             (.fork 616915
               (.leaf 609235 b19)
               (.leaf 616915 b20))))
         (.fork 655315
           (.fork 639955
             (.fork 632275
               (.leaf 624595 b21)
               (.leaf 632275 b22))
             (.fork 647635
               (.leaf 639955 b23)
               (.leaf 647635 b24)))
           (.fork 670675
             (.fork 662995
               (.leaf 655315 b25)
               (.leaf 662995 b26))
             (.fork 678355
               (.leaf 670675 b27)
               (.leaf 678355 b28))))))
     (.fork 793555
       (.fork 739795
         (.fork 709075
           (.fork 693715
             (.leaf 686035 b29)
             (.fork 701395
               (.leaf 693715 b30)
               (.leaf 701395 b31)))
           (.fork 724435
             (.fork 716755
               (.leaf 709075 b32)
               (.leaf 716755 b33))
             (.fork 732115
               (.leaf 724435 b34)
               (.leaf 732115 b35))))
         (.fork 762835
           (.fork 747475
             (.leaf 739795 b36)
             (.fork 755155
               (.leaf 747475 b37)
               (.leaf 755155 b38)))
           (.fork 778195
             (.fork 770515
               (.leaf 762835 b39)
               (.leaf 770515 b40))
             (.fork 785875
               (.leaf 778195 b41)
               (.leaf 785875 b42)))))
       (.fork 847315
         (.fork 816595
           (.fork 801235
             (.leaf 793555 b43)
             (.fork 808915
               (.leaf 801235 b44)
               (.leaf 808915 b45)))
           (.fork 831955
             (.fork 824275
               (.leaf 816595 b46)
               (.leaf 824275 b47))
             (.fork 839635
               (.leaf 831955 b48)
               (.leaf 839635 b49))))
         (.fork 878035
           (.fork 862675
             (.fork 854995
               (.leaf 847315 b50)
               (.leaf 854995 b51))
             (.fork 870355
               (.leaf 862675 b52)
               (.leaf 870355 b53)))
           (.fork 893395
             (.fork 885715
               (.leaf 878035 b54)
               (.leaf 885715 b55))
             (.fork 901075
               (.leaf 893395 b56)
               (.leaf 901075 b57)))))))
   (.fork 1131475
     (.fork 1016275
       (.fork 962515
         (.fork 931795
           (.fork 916435
             (.leaf 908755 b58)
             (.fork 924115
               (.leaf 916435 b59)
               (.leaf 924115 b60)))
           (.fork 947155
             (.fork 939475
               (.leaf 931795 b61)
               (.leaf 939475 b62))
             (.fork 954835
               (.leaf 947155 b63)
               (.leaf 954835 b64))))
         (.fork 985555
           (.fork 970195
             (.leaf 962515 b65)
             (.fork 977875
               (.leaf 970195 b66)
               (.leaf 977875 b67)))
           (.fork 1000915
             (.fork 993235
               (.leaf 985555 b68)
               (.leaf 993235 b69))
             (.fork 1008595
               (.leaf 1000915 b70)
               (.leaf 1008595 b71)))))
       (.fork 1070035
         (.fork 1039315
           (.fork 1023955
             (.leaf 1016275 b72)
             (.fork 1031635
               (.leaf 1023955 b73)
               (.leaf 1031635 b74)))
           (.fork 1054675
             (.fork 1046995
               (.leaf 1039315 b75)
               (.leaf 1046995 b76))
             (.fork 1062355
               (.leaf 1054675 b77)
               (.leaf 1062355 b78))))
         (.fork 1100755
           (.fork 1085395
             (.fork 1077715
               (.leaf 1070035 b79)
               (.leaf 1077715 b80))
             (.fork 1093075
               (.leaf 1085395 b81)
               (.leaf 1093075 b82)))
           (.fork 1116115
             (.fork 1108435
               (.leaf 1100755 b83)
               (.leaf 1108435 b84))
             (.fork 1123795
               (.leaf 1116115 b85)
               (.leaf 1123795 b86))))))
     (.fork 1246675
       (.fork 1185235
         (.fork 1154515
           (.fork 1139155
             (.leaf 1131475 b87)
             (.fork 1146835
               (.leaf 1139155 b88)
               (.leaf 1146835 b89)))
           (.fork 1169875
             (.fork 1162195
               (.leaf 1154515 b90)
               (.leaf 1162195 b91))
             (.fork 1177555
               (.leaf 1169875 b92)
               (.leaf 1177555 b93))))
         (.fork 1215955
           (.fork 1200595
             (.fork 1192915
               (.leaf 1185235 b94)
               (.leaf 1192915 b95))
             (.fork 1208275
               (.leaf 1200595 b96)
               (.leaf 1208275 b97)))
           (.fork 1231315
             (.fork 1223635
               (.leaf 1215955 b98)
               (.leaf 1223635 b99))
             (.fork 1238995
               (.leaf 1231315 b100)
               (.leaf 1238995 b101)))))
       (.fork 1300435
         (.fork 1269715
           (.fork 1254355
             (.leaf 1246675 b102)
             (.fork 1262035
               (.leaf 1254355 b103)
               (.leaf 1262035 b104)))
           (.fork 1285075
             (.fork 1277395
               (.leaf 1269715 b105)
               (.leaf 1277395 b106))
             (.fork 1292755
               (.leaf 1285075 b107)
               (.leaf 1292755 b108))))
         (.fork 1331155
           (.fork 1315795
             (.fork 1308115
               (.leaf 1300435 b109)
               (.leaf 1308115 b110))
             (.fork 1323475
               (.leaf 1315795 b111)
               (.leaf 1323475 b112)))
           (.fork 1346515
             (.fork 1338835
               (.leaf 1331155 b113)
               (.leaf 1338835 b114))
             (.fork 1354195
               (.leaf 1346515 b115)
               (.leaf 1354195 b116)))))))) =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++ b59 ++ b60 ++ b61 ++ b62 ++ b63 ++ b64 ++ b65 ++ b66 ++ b67 ++ b68 ++ b69 ++ b70 ++ b71 ++ b72 ++ b73 ++ b74 ++ b75 ++ b76 ++ b77 ++ b78 ++ b79 ++ b80 ++ b81 ++ b82 ++ b83 ++ b84 ++ b85 ++ b86 ++ b87 ++ b88 ++ b89 ++ b90 ++ b91 ++ b92 ++ b93 ++ b94 ++ b95 ++ b96 ++ b97 ++ b98 ++ b99 ++ b100 ++ b101 ++ b102 ++ b103 ++ b104 ++ b105 ++ b106 ++ b107 ++ b108 ++ b109 ++ b110 ++ b111 ++ b112 ++ b113 ++ b114 ++ b115 ++ b116 := by
  simp only [Catalog.packets,←List.append_assoc]

theorem index4_eq : index4.packets = Keys4.before :=
  shape4 Keys4.beforeBatch0 Keys4.beforeBatch1 Keys4.beforeBatch2 Keys4.beforeBatch3 Keys4.beforeBatch4 Keys4.beforeBatch5 Keys4.beforeBatch6 Keys4.beforeBatch7 Keys4.beforeBatch8 Keys4.beforeBatch9 Keys4.beforeBatch10 Keys4.beforeBatch11 Keys4.beforeBatch12 Keys4.beforeBatch13 Keys4.beforeBatch14 Keys4.beforeBatch15 Keys4.beforeBatch16 Keys4.beforeBatch17 Keys4.beforeBatch18 Keys4.beforeBatch19 Keys4.beforeBatch20 Keys4.beforeBatch21 Keys4.beforeBatch22 Keys4.beforeBatch23 Keys4.beforeBatch24 Keys4.beforeBatch25 Keys4.beforeBatch26 Keys4.beforeBatch27 Keys4.beforeBatch28 Keys4.beforeBatch29 Keys4.beforeBatch30 Keys4.beforeBatch31 Keys4.beforeBatch32 Keys4.beforeBatch33 Keys4.beforeBatch34 Keys4.beforeBatch35 Keys4.beforeBatch36 Keys4.beforeBatch37 Keys4.beforeBatch38 Keys4.beforeBatch39 Keys4.beforeBatch40 Keys4.beforeBatch41 Keys4.beforeBatch42 Keys4.beforeBatch43 Keys4.beforeBatch44 Keys4.beforeBatch45 Keys4.beforeBatch46 Keys4.beforeBatch47 Keys4.beforeBatch48 Keys4.beforeBatch49 Keys4.beforeBatch50 Keys4.beforeBatch51 Keys4.beforeBatch52 Keys4.beforeBatch53 Keys4.beforeBatch54 Keys4.beforeBatch55 Keys4.beforeBatch56 Keys4.beforeBatch57 Keys4.beforeBatch58 Keys4.beforeBatch59 Keys4.beforeBatch60 Keys4.beforeBatch61 Keys4.beforeBatch62 Keys4.beforeBatch63 Keys4.beforeBatch64 Keys4.beforeBatch65 Keys4.beforeBatch66 Keys4.beforeBatch67 Keys4.beforeBatch68 Keys4.beforeBatch69 Keys4.beforeBatch70 Keys4.beforeBatch71 Keys4.beforeBatch72 Keys4.beforeBatch73 Keys4.beforeBatch74 Keys4.beforeBatch75 Keys4.beforeBatch76 Keys4.beforeBatch77 Keys4.beforeBatch78 Keys4.beforeBatch79 Keys4.beforeBatch80 Keys4.beforeBatch81 Keys4.beforeBatch82 Keys4.beforeBatch83 Keys4.beforeBatch84 Keys4.beforeBatch85 Keys4.beforeBatch86 Keys4.beforeBatch87 Keys4.beforeBatch88 Keys4.beforeBatch89 Keys4.beforeBatch90 Keys4.beforeBatch91 Keys4.beforeBatch92 Keys4.beforeBatch93 Keys4.beforeBatch94 Keys4.beforeBatch95 Keys4.beforeBatch96 Keys4.beforeBatch97 Keys4.beforeBatch98 Keys4.beforeBatch99 Keys4.beforeBatch100 Keys4.beforeBatch101 Keys4.beforeBatch102 Keys4.beforeBatch103 Keys4.beforeBatch104 Keys4.beforeBatch105 Keys4.beforeBatch106 Keys4.beforeBatch107 Keys4.beforeBatch108 Keys4.beforeBatch109 Keys4.beforeBatch110 Keys4.beforeBatch111 Keys4.beforeBatch112 Keys4.beforeBatch113 Keys4.beforeBatch114 Keys4.beforeBatch115 Keys4.beforeBatch116

def index5 : Catalog :=
  (.fork 1766562
    (.fork 1559202
      (.fork 1459362
        (.fork 1405602
          (.fork 1382562
            (.fork 1367202
              (.leaf 1359522 Keys5.beforeBatch0)
              (.fork 1374882
                (.leaf 1367202 Keys5.beforeBatch1)
                (.leaf 1374882 Keys5.beforeBatch2)))
            (.fork 1390242
              (.leaf 1382562 Keys5.beforeBatch3)
              (.fork 1397922
                (.leaf 1390242 Keys5.beforeBatch4)
                (.leaf 1397922 Keys5.beforeBatch5))))
          (.fork 1428642
            (.fork 1413282
              (.leaf 1405602 Keys5.beforeBatch6)
              (.fork 1420962
                (.leaf 1413282 Keys5.beforeBatch7)
                (.leaf 1420962 Keys5.beforeBatch8)))
            (.fork 1444002
              (.fork 1436322
                (.leaf 1428642 Keys5.beforeBatch9)
                (.leaf 1436322 Keys5.beforeBatch10))
              (.fork 1451682
                (.leaf 1444002 Keys5.beforeBatch11)
                (.leaf 1451682 Keys5.beforeBatch12)))))
        (.fork 1505442
          (.fork 1482402
            (.fork 1467042
              (.leaf 1459362 Keys5.beforeBatch13)
              (.fork 1474722
                (.leaf 1467042 Keys5.beforeBatch14)
                (.leaf 1474722 Keys5.beforeBatch15)))
            (.fork 1490082
              (.leaf 1482402 Keys5.beforeBatch16)
              (.fork 1497762
                (.leaf 1490082 Keys5.beforeBatch17)
                (.leaf 1497762 Keys5.beforeBatch18))))
          (.fork 1528482
            (.fork 1513122
              (.leaf 1505442 Keys5.beforeBatch19)
              (.fork 1520802
                (.leaf 1513122 Keys5.beforeBatch20)
                (.leaf 1520802 Keys5.beforeBatch21)))
            (.fork 1543842
              (.fork 1536162
                (.leaf 1528482 Keys5.beforeBatch22)
                (.leaf 1536162 Keys5.beforeBatch23))
              (.fork 1551522
                (.leaf 1543842 Keys5.beforeBatch24)
                (.leaf 1551522 Keys5.beforeBatch25))))))
      (.fork 1659042
        (.fork 1605282
          (.fork 1582242
            (.fork 1566882
              (.leaf 1559202 Keys5.beforeBatch26)
              (.fork 1574562
                (.leaf 1566882 Keys5.beforeBatch27)
                (.leaf 1574562 Keys5.beforeBatch28)))
            (.fork 1589922
              (.leaf 1582242 Keys5.beforeBatch29)
              (.fork 1597602
                (.leaf 1589922 Keys5.beforeBatch30)
                (.leaf 1597602 Keys5.beforeBatch31))))
          (.fork 1628322
            (.fork 1612962
              (.leaf 1605282 Keys5.beforeBatch32)
              (.fork 1620642
                (.leaf 1612962 Keys5.beforeBatch33)
                (.leaf 1620642 Keys5.beforeBatch34)))
            (.fork 1643682
              (.fork 1636002
                (.leaf 1628322 Keys5.beforeBatch35)
                (.leaf 1636002 Keys5.beforeBatch36))
              (.fork 1651362
                (.leaf 1643682 Keys5.beforeBatch37)
                (.leaf 1651362 Keys5.beforeBatch38)))))
        (.fork 1712802
          (.fork 1682082
            (.fork 1666722
              (.leaf 1659042 Keys5.beforeBatch39)
              (.fork 1674402
                (.leaf 1666722 Keys5.beforeBatch40)
                (.leaf 1674402 Keys5.beforeBatch41)))
            (.fork 1697442
              (.fork 1689762
                (.leaf 1682082 Keys5.beforeBatch42)
                (.leaf 1689762 Keys5.beforeBatch43))
              (.fork 1705122
                (.leaf 1697442 Keys5.beforeBatch44)
                (.leaf 1705122 Keys5.beforeBatch45))))
          (.fork 1735842
            (.fork 1720482
              (.leaf 1712802 Keys5.beforeBatch46)
              (.fork 1728162
                (.leaf 1720482 Keys5.beforeBatch47)
                (.leaf 1728162 Keys5.beforeBatch48)))
            (.fork 1751202
              (.fork 1743522
                (.leaf 1735842 Keys5.beforeBatch49)
                (.leaf 1743522 Keys5.beforeBatch50))
              (.fork 1758882
                (.leaf 1751202 Keys5.beforeBatch51)
                (.leaf 1758882 Keys5.beforeBatch52)))))))
    (.fork 1973922
      (.fork 1866402
        (.fork 1812642
          (.fork 1789602
            (.fork 1774242
              (.leaf 1766562 Keys5.beforeBatch53)
              (.fork 1781922
                (.leaf 1774242 Keys5.beforeBatch54)
                (.leaf 1781922 Keys5.beforeBatch55)))
            (.fork 1797282
              (.leaf 1789602 Keys5.beforeBatch56)
              (.fork 1804962
                (.leaf 1797282 Keys5.beforeBatch57)
                (.leaf 1804962 Keys5.beforeBatch58))))
          (.fork 1835682
            (.fork 1820322
              (.leaf 1812642 Keys5.beforeBatch59)
              (.fork 1828002
                (.leaf 1820322 Keys5.beforeBatch60)
                (.leaf 1828002 Keys5.beforeBatch61)))
            (.fork 1851042
              (.fork 1843362
                (.leaf 1835682 Keys5.beforeBatch62)
                (.leaf 1843362 Keys5.beforeBatch63))
              (.fork 1858722
                (.leaf 1851042 Keys5.beforeBatch64)
                (.leaf 1858722 Keys5.beforeBatch65)))))
        (.fork 1920162
          (.fork 1889442
            (.fork 1874082
              (.leaf 1866402 Keys5.beforeBatch66)
              (.fork 1881762
                (.leaf 1874082 Keys5.beforeBatch67)
                (.leaf 1881762 Keys5.beforeBatch68)))
            (.fork 1904802
              (.fork 1897122
                (.leaf 1889442 Keys5.beforeBatch69)
                (.leaf 1897122 Keys5.beforeBatch70))
              (.fork 1912482
                (.leaf 1904802 Keys5.beforeBatch71)
                (.leaf 1912482 Keys5.beforeBatch72))))
          (.fork 1943202
            (.fork 1927842
              (.leaf 1920162 Keys5.beforeBatch73)
              (.fork 1935522
                (.leaf 1927842 Keys5.beforeBatch74)
                (.leaf 1935522 Keys5.beforeBatch75)))
            (.fork 1958562
              (.fork 1950882
                (.leaf 1943202 Keys5.beforeBatch76)
                (.leaf 1950882 Keys5.beforeBatch77))
              (.fork 1966242
                (.leaf 1958562 Keys5.beforeBatch78)
                (.leaf 1966242 Keys5.beforeBatch79))))))
      (.fork 2073762
        (.fork 2020002
          (.fork 1996962
            (.fork 1981602
              (.leaf 1973922 Keys5.beforeBatch80)
              (.fork 1989282
                (.leaf 1981602 Keys5.beforeBatch81)
                (.leaf 1989282 Keys5.beforeBatch82)))
            (.fork 2004642
              (.leaf 1996962 Keys5.beforeBatch83)
              (.fork 2012322
                (.leaf 2004642 Keys5.beforeBatch84)
                (.leaf 2012322 Keys5.beforeBatch85))))
          (.fork 2043042
            (.fork 2027682
              (.leaf 2020002 Keys5.beforeBatch86)
              (.fork 2035362
                (.leaf 2027682 Keys5.beforeBatch87)
                (.leaf 2035362 Keys5.beforeBatch88)))
            (.fork 2058402
              (.fork 2050722
                (.leaf 2043042 Keys5.beforeBatch89)
                (.leaf 2050722 Keys5.beforeBatch90))
              (.fork 2066082
                (.leaf 2058402 Keys5.beforeBatch91)
                (.leaf 2066082 Keys5.beforeBatch92)))))
        (.fork 2127522
          (.fork 2096802
            (.fork 2081442
              (.leaf 2073762 Keys5.beforeBatch93)
              (.fork 2089122
                (.leaf 2081442 Keys5.beforeBatch94)
                (.leaf 2089122 Keys5.beforeBatch95)))
            (.fork 2112162
              (.fork 2104482
                (.leaf 2096802 Keys5.beforeBatch96)
                (.leaf 2104482 Keys5.beforeBatch97))
              (.fork 2119842
                (.leaf 2112162 Keys5.beforeBatch98)
                (.leaf 2119842 Keys5.beforeBatch99))))
          (.fork 2150562
            (.fork 2135202
              (.leaf 2127522 Keys5.beforeBatch100)
              (.fork 2142882
                (.leaf 2135202 Keys5.beforeBatch101)
                (.leaf 2142882 Keys5.beforeBatch102)))
            (.fork 2165922
              (.fork 2158242
                (.leaf 2150562 Keys5.beforeBatch103)
                (.leaf 2158242 Keys5.beforeBatch104))
              (.fork 2173602
                (.leaf 2165922 Keys5.beforeBatch105)
                (.leaf 2173602 Keys5.beforeBatch106))))))))

private theorem shape5 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 b64 b65 b66 b67 b68 b69 b70 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b81 b82 b83 b84 b85 b86 b87 b88 b89 b90 b91 b92 b93 b94 b95 b96 b97 b98 b99 b100 b101 b102 b103 b104 b105 b106 : List (ℕ × ℕ)) :
    Catalog.packets (.fork 1766562
   (.fork 1559202
     (.fork 1459362
       (.fork 1405602
         (.fork 1382562
           (.fork 1367202
             (.leaf 1359522 b0)
             (.fork 1374882
               (.leaf 1367202 b1)
               (.leaf 1374882 b2)))
           (.fork 1390242
             (.leaf 1382562 b3)
             (.fork 1397922
               (.leaf 1390242 b4)
               (.leaf 1397922 b5))))
         (.fork 1428642
           (.fork 1413282
             (.leaf 1405602 b6)
             (.fork 1420962
               (.leaf 1413282 b7)
               (.leaf 1420962 b8)))
           (.fork 1444002
             (.fork 1436322
               (.leaf 1428642 b9)
               (.leaf 1436322 b10))
             (.fork 1451682
               (.leaf 1444002 b11)
               (.leaf 1451682 b12)))))
       (.fork 1505442
         (.fork 1482402
           (.fork 1467042
             (.leaf 1459362 b13)
             (.fork 1474722
               (.leaf 1467042 b14)
               (.leaf 1474722 b15)))
           (.fork 1490082
             (.leaf 1482402 b16)
             (.fork 1497762
               (.leaf 1490082 b17)
               (.leaf 1497762 b18))))
         (.fork 1528482
           (.fork 1513122
             (.leaf 1505442 b19)
             (.fork 1520802
               (.leaf 1513122 b20)
               (.leaf 1520802 b21)))
           (.fork 1543842
             (.fork 1536162
               (.leaf 1528482 b22)
               (.leaf 1536162 b23))
             (.fork 1551522
               (.leaf 1543842 b24)
               (.leaf 1551522 b25))))))
     (.fork 1659042
       (.fork 1605282
         (.fork 1582242
           (.fork 1566882
             (.leaf 1559202 b26)
             (.fork 1574562
               (.leaf 1566882 b27)
               (.leaf 1574562 b28)))
           (.fork 1589922
             (.leaf 1582242 b29)
             (.fork 1597602
               (.leaf 1589922 b30)
               (.leaf 1597602 b31))))
         (.fork 1628322
           (.fork 1612962
             (.leaf 1605282 b32)
             (.fork 1620642
               (.leaf 1612962 b33)
               (.leaf 1620642 b34)))
           (.fork 1643682
             (.fork 1636002
               (.leaf 1628322 b35)
               (.leaf 1636002 b36))
             (.fork 1651362
               (.leaf 1643682 b37)
               (.leaf 1651362 b38)))))
       (.fork 1712802
         (.fork 1682082
           (.fork 1666722
             (.leaf 1659042 b39)
             (.fork 1674402
               (.leaf 1666722 b40)
               (.leaf 1674402 b41)))
           (.fork 1697442
             (.fork 1689762
               (.leaf 1682082 b42)
               (.leaf 1689762 b43))
             (.fork 1705122
               (.leaf 1697442 b44)
               (.leaf 1705122 b45))))
         (.fork 1735842
           (.fork 1720482
             (.leaf 1712802 b46)
             (.fork 1728162
               (.leaf 1720482 b47)
               (.leaf 1728162 b48)))
           (.fork 1751202
             (.fork 1743522
               (.leaf 1735842 b49)
               (.leaf 1743522 b50))
             (.fork 1758882
               (.leaf 1751202 b51)
               (.leaf 1758882 b52)))))))
   (.fork 1973922
     (.fork 1866402
       (.fork 1812642
         (.fork 1789602
           (.fork 1774242
             (.leaf 1766562 b53)
             (.fork 1781922
               (.leaf 1774242 b54)
               (.leaf 1781922 b55)))
           (.fork 1797282
             (.leaf 1789602 b56)
             (.fork 1804962
               (.leaf 1797282 b57)
               (.leaf 1804962 b58))))
         (.fork 1835682
           (.fork 1820322
             (.leaf 1812642 b59)
             (.fork 1828002
               (.leaf 1820322 b60)
               (.leaf 1828002 b61)))
           (.fork 1851042
             (.fork 1843362
               (.leaf 1835682 b62)
               (.leaf 1843362 b63))
             (.fork 1858722
               (.leaf 1851042 b64)
               (.leaf 1858722 b65)))))
       (.fork 1920162
         (.fork 1889442
           (.fork 1874082
             (.leaf 1866402 b66)
             (.fork 1881762
               (.leaf 1874082 b67)
               (.leaf 1881762 b68)))
           (.fork 1904802
             (.fork 1897122
               (.leaf 1889442 b69)
               (.leaf 1897122 b70))
             (.fork 1912482
               (.leaf 1904802 b71)
               (.leaf 1912482 b72))))
         (.fork 1943202
           (.fork 1927842
             (.leaf 1920162 b73)
             (.fork 1935522
               (.leaf 1927842 b74)
               (.leaf 1935522 b75)))
           (.fork 1958562
             (.fork 1950882
               (.leaf 1943202 b76)
               (.leaf 1950882 b77))
             (.fork 1966242
               (.leaf 1958562 b78)
               (.leaf 1966242 b79))))))
     (.fork 2073762
       (.fork 2020002
         (.fork 1996962
           (.fork 1981602
             (.leaf 1973922 b80)
             (.fork 1989282
               (.leaf 1981602 b81)
               (.leaf 1989282 b82)))
           (.fork 2004642
             (.leaf 1996962 b83)
             (.fork 2012322
               (.leaf 2004642 b84)
               (.leaf 2012322 b85))))
         (.fork 2043042
           (.fork 2027682
             (.leaf 2020002 b86)
             (.fork 2035362
               (.leaf 2027682 b87)
               (.leaf 2035362 b88)))
           (.fork 2058402
             (.fork 2050722
               (.leaf 2043042 b89)
               (.leaf 2050722 b90))
             (.fork 2066082
               (.leaf 2058402 b91)
               (.leaf 2066082 b92)))))
       (.fork 2127522
         (.fork 2096802
           (.fork 2081442
             (.leaf 2073762 b93)
             (.fork 2089122
               (.leaf 2081442 b94)
               (.leaf 2089122 b95)))
           (.fork 2112162
             (.fork 2104482
               (.leaf 2096802 b96)
               (.leaf 2104482 b97))
             (.fork 2119842
               (.leaf 2112162 b98)
               (.leaf 2119842 b99))))
         (.fork 2150562
           (.fork 2135202
             (.leaf 2127522 b100)
             (.fork 2142882
               (.leaf 2135202 b101)
               (.leaf 2142882 b102)))
           (.fork 2165922
             (.fork 2158242
               (.leaf 2150562 b103)
               (.leaf 2158242 b104))
             (.fork 2173602
               (.leaf 2165922 b105)
               (.leaf 2173602 b106)))))))) =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++ b59 ++ b60 ++ b61 ++ b62 ++ b63 ++ b64 ++ b65 ++ b66 ++ b67 ++ b68 ++ b69 ++ b70 ++ b71 ++ b72 ++ b73 ++ b74 ++ b75 ++ b76 ++ b77 ++ b78 ++ b79 ++ b80 ++ b81 ++ b82 ++ b83 ++ b84 ++ b85 ++ b86 ++ b87 ++ b88 ++ b89 ++ b90 ++ b91 ++ b92 ++ b93 ++ b94 ++ b95 ++ b96 ++ b97 ++ b98 ++ b99 ++ b100 ++ b101 ++ b102 ++ b103 ++ b104 ++ b105 ++ b106 := by
  simp only [Catalog.packets,←List.append_assoc]

theorem index5_eq : index5.packets = Keys5.before :=
  shape5 Keys5.beforeBatch0 Keys5.beforeBatch1 Keys5.beforeBatch2 Keys5.beforeBatch3 Keys5.beforeBatch4 Keys5.beforeBatch5 Keys5.beforeBatch6 Keys5.beforeBatch7 Keys5.beforeBatch8 Keys5.beforeBatch9 Keys5.beforeBatch10 Keys5.beforeBatch11 Keys5.beforeBatch12 Keys5.beforeBatch13 Keys5.beforeBatch14 Keys5.beforeBatch15 Keys5.beforeBatch16 Keys5.beforeBatch17 Keys5.beforeBatch18 Keys5.beforeBatch19 Keys5.beforeBatch20 Keys5.beforeBatch21 Keys5.beforeBatch22 Keys5.beforeBatch23 Keys5.beforeBatch24 Keys5.beforeBatch25 Keys5.beforeBatch26 Keys5.beforeBatch27 Keys5.beforeBatch28 Keys5.beforeBatch29 Keys5.beforeBatch30 Keys5.beforeBatch31 Keys5.beforeBatch32 Keys5.beforeBatch33 Keys5.beforeBatch34 Keys5.beforeBatch35 Keys5.beforeBatch36 Keys5.beforeBatch37 Keys5.beforeBatch38 Keys5.beforeBatch39 Keys5.beforeBatch40 Keys5.beforeBatch41 Keys5.beforeBatch42 Keys5.beforeBatch43 Keys5.beforeBatch44 Keys5.beforeBatch45 Keys5.beforeBatch46 Keys5.beforeBatch47 Keys5.beforeBatch48 Keys5.beforeBatch49 Keys5.beforeBatch50 Keys5.beforeBatch51 Keys5.beforeBatch52 Keys5.beforeBatch53 Keys5.beforeBatch54 Keys5.beforeBatch55 Keys5.beforeBatch56 Keys5.beforeBatch57 Keys5.beforeBatch58 Keys5.beforeBatch59 Keys5.beforeBatch60 Keys5.beforeBatch61 Keys5.beforeBatch62 Keys5.beforeBatch63 Keys5.beforeBatch64 Keys5.beforeBatch65 Keys5.beforeBatch66 Keys5.beforeBatch67 Keys5.beforeBatch68 Keys5.beforeBatch69 Keys5.beforeBatch70 Keys5.beforeBatch71 Keys5.beforeBatch72 Keys5.beforeBatch73 Keys5.beforeBatch74 Keys5.beforeBatch75 Keys5.beforeBatch76 Keys5.beforeBatch77 Keys5.beforeBatch78 Keys5.beforeBatch79 Keys5.beforeBatch80 Keys5.beforeBatch81 Keys5.beforeBatch82 Keys5.beforeBatch83 Keys5.beforeBatch84 Keys5.beforeBatch85 Keys5.beforeBatch86 Keys5.beforeBatch87 Keys5.beforeBatch88 Keys5.beforeBatch89 Keys5.beforeBatch90 Keys5.beforeBatch91 Keys5.beforeBatch92 Keys5.beforeBatch93 Keys5.beforeBatch94 Keys5.beforeBatch95 Keys5.beforeBatch96 Keys5.beforeBatch97 Keys5.beforeBatch98 Keys5.beforeBatch99 Keys5.beforeBatch100 Keys5.beforeBatch101 Keys5.beforeBatch102 Keys5.beforeBatch103 Keys5.beforeBatch104 Keys5.beforeBatch105 Keys5.beforeBatch106

def index6 : Catalog :=
  (.fork 2285568
    (.fork 2231808
      (.fork 2201088
        (.fork 2185728
          (.leaf 2178048 Keys6.beforeBatch0)
          (.fork 2193408
            (.leaf 2185728 Keys6.beforeBatch1)
            (.leaf 2193408 Keys6.beforeBatch2)))
        (.fork 2216448
          (.fork 2208768
            (.leaf 2201088 Keys6.beforeBatch3)
            (.leaf 2208768 Keys6.beforeBatch4))
          (.fork 2224128
            (.leaf 2216448 Keys6.beforeBatch5)
            (.leaf 2224128 Keys6.beforeBatch6))))
      (.fork 2254848
        (.fork 2239488
          (.leaf 2231808 Keys6.beforeBatch7)
          (.fork 2247168
            (.leaf 2239488 Keys6.beforeBatch8)
            (.leaf 2247168 Keys6.beforeBatch9)))
        (.fork 2270208
          (.fork 2262528
            (.leaf 2254848 Keys6.beforeBatch10)
            (.leaf 2262528 Keys6.beforeBatch11))
          (.fork 2277888
            (.leaf 2270208 Keys6.beforeBatch12)
            (.leaf 2277888 Keys6.beforeBatch13)))))
    (.fork 2339328
      (.fork 2308608
        (.fork 2293248
          (.leaf 2285568 Keys6.beforeBatch14)
          (.fork 2300928
            (.leaf 2293248 Keys6.beforeBatch15)
            (.leaf 2300928 Keys6.beforeBatch16)))
        (.fork 2323968
          (.fork 2316288
            (.leaf 2308608 Keys6.beforeBatch17)
            (.leaf 2316288 Keys6.beforeBatch18))
          (.fork 2331648
            (.leaf 2323968 Keys6.beforeBatch19)
            (.leaf 2331648 Keys6.beforeBatch20))))
      (.fork 2370048
        (.fork 2354688
          (.fork 2347008
            (.leaf 2339328 Keys6.beforeBatch21)
            (.leaf 2347008 Keys6.beforeBatch22))
          (.fork 2362368
            (.leaf 2354688 Keys6.beforeBatch23)
            (.leaf 2362368 Keys6.beforeBatch24)))
        (.fork 2385408
          (.fork 2377728
            (.leaf 2370048 Keys6.beforeBatch25)
            (.leaf 2377728 Keys6.beforeBatch26))
          (.fork 2393088
            (.leaf 2385408 Keys6.beforeBatch27)
            (.leaf 2393088 Keys6.beforeBatch28))))))

private theorem shape6 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 : List (ℕ × ℕ)) :
    Catalog.packets (.fork 2285568
   (.fork 2231808
     (.fork 2201088
       (.fork 2185728
         (.leaf 2178048 b0)
         (.fork 2193408
           (.leaf 2185728 b1)
           (.leaf 2193408 b2)))
       (.fork 2216448
         (.fork 2208768
           (.leaf 2201088 b3)
           (.leaf 2208768 b4))
         (.fork 2224128
           (.leaf 2216448 b5)
           (.leaf 2224128 b6))))
     (.fork 2254848
       (.fork 2239488
         (.leaf 2231808 b7)
         (.fork 2247168
           (.leaf 2239488 b8)
           (.leaf 2247168 b9)))
       (.fork 2270208
         (.fork 2262528
           (.leaf 2254848 b10)
           (.leaf 2262528 b11))
         (.fork 2277888
           (.leaf 2270208 b12)
           (.leaf 2277888 b13)))))
   (.fork 2339328
     (.fork 2308608
       (.fork 2293248
         (.leaf 2285568 b14)
         (.fork 2300928
           (.leaf 2293248 b15)
           (.leaf 2300928 b16)))
       (.fork 2323968
         (.fork 2316288
           (.leaf 2308608 b17)
           (.leaf 2316288 b18))
         (.fork 2331648
           (.leaf 2323968 b19)
           (.leaf 2331648 b20))))
     (.fork 2370048
       (.fork 2354688
         (.fork 2347008
           (.leaf 2339328 b21)
           (.leaf 2347008 b22))
         (.fork 2362368
           (.leaf 2354688 b23)
           (.leaf 2362368 b24)))
       (.fork 2385408
         (.fork 2377728
           (.leaf 2370048 b25)
           (.leaf 2377728 b26))
         (.fork 2393088
           (.leaf 2385408 b27)
           (.leaf 2393088 b28)))))) =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 := by
  simp only [Catalog.packets,←List.append_assoc]

theorem index6_eq : index6.packets = Keys6.before :=
  shape6 Keys6.beforeBatch0 Keys6.beforeBatch1 Keys6.beforeBatch2 Keys6.beforeBatch3 Keys6.beforeBatch4 Keys6.beforeBatch5 Keys6.beforeBatch6 Keys6.beforeBatch7 Keys6.beforeBatch8 Keys6.beforeBatch9 Keys6.beforeBatch10 Keys6.beforeBatch11 Keys6.beforeBatch12 Keys6.beforeBatch13 Keys6.beforeBatch14 Keys6.beforeBatch15 Keys6.beforeBatch16 Keys6.beforeBatch17 Keys6.beforeBatch18 Keys6.beforeBatch19 Keys6.beforeBatch20 Keys6.beforeBatch21 Keys6.beforeBatch22 Keys6.beforeBatch23 Keys6.beforeBatch24 Keys6.beforeBatch25 Keys6.beforeBatch26 Keys6.beforeBatch27 Keys6.beforeBatch28

def fullIndex : Catalog :=
  (.fork 76519
     (.fork 193
       index0
       (.fork 5693
         index1
         index2))
     (.fork 1359522
       (.fork 463315
         index3
         index4)
       (.fork 2178048
         index5
         index6)))

theorem index_correct : keysOf fullIndex.packets = allFront := by
  simp only [fullIndex, Catalog.packets, index0_eq, index1_eq, index2_eq, index3_eq,
    index4_eq, index5_eq, index6_eq, keys_append, allFront, List.append_assoc]

end T17.Maps.Walk
#print axioms T17.Maps.Walk.index_correct
