import T17.RankFilteredTail
import T17.RankFilteredKeys3
import T17.ScreenKeys3
/-! Exact 80-block suffixes for deficit 3. -/
namespace T17.Rank.Filtered.D3.Cuts
open T17.Rank.Fast T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false

def src30 : Input := beforeBatch30
def src29 : Input := beforeBatch29 ++ src30
def src28 : Input := beforeBatch28 ++ src29
def src27 : Input := beforeBatch27 ++ src28
def src26 : Input := beforeBatch26 ++ src27
def src25 : Input := beforeBatch25 ++ src26
def src24 : Input := beforeBatch24 ++ src25
def src23 : Input := beforeBatch23 ++ src24
def src22 : Input := beforeBatch22 ++ src23
def src21 : Input := beforeBatch21 ++ src22
def src20 : Input := beforeBatch20 ++ src21
def src19 : Input := beforeBatch19 ++ src20
def src18 : Input := beforeBatch18 ++ src19
def src17 : Input := beforeBatch17 ++ src18
def src16 : Input := beforeBatch16 ++ src17
def src15 : Input := beforeBatch15 ++ src16
def src14 : Input := beforeBatch14 ++ src15
def src13 : Input := beforeBatch13 ++ src14
def src12 : Input := beforeBatch12 ++ src13
def src11 : Input := beforeBatch11 ++ src12
def src10 : Input := beforeBatch10 ++ src11
def src9 : Input := beforeBatch9 ++ src10
def src8 : Input := beforeBatch8 ++ src9
def src7 : Input := beforeBatch7 ++ src8
def src6 : Input := beforeBatch6 ++ src7
def src5 : Input := beforeBatch5 ++ src6
def src4 : Input := beforeBatch4 ++ src5
def src3 : Input := beforeBatch3 ++ src4
def src2 : Input := beforeBatch2 ++ src3
def src1 : Input := beforeBatch1 ++ src2
def src0 : Input := beforeBatch0 ++ src1
private theorem shapes (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 : Input) :
  h0 ++ h1 ++ h2 ++ h3 ++ h4 ++ h5 ++ h6 ++ h7 ++ h8 ++ h9 ++ h10 ++ h11 ++ h12 ++ h13 ++ h14 ++ h15 ++ h16 ++ h17 ++ h18 ++ h19 ++ h20 ++ h21 ++ h22 ++ h23 ++ h24 ++ h25 ++ h26 ++ h27 ++ h28 ++ h29 ++ h30 =
  h0 ++ (h1 ++ (h2 ++ (h3 ++ (h4 ++ (h5 ++ (h6 ++ (h7 ++ (h8 ++ (h9 ++ (h10 ++ (h11 ++ (h12 ++ (h13 ++ (h14 ++ (h15 ++ (h16 ++ (h17 ++ (h18 ++ (h19 ++ (h20 ++ (h21 ++ (h22 ++ (h23 ++ (h24 ++ (h25 ++ (h26 ++ (h27 ++ (h28 ++ (h29 ++ (h30)))))))))))))))))))))))))))))) := by
  simp only [List.append_assoc]
theorem s0 : before.drop 0 = src0 := by
  rw [List.drop_zero]
  unfold before src0 src1 src2 src3 src4 src5 src6 src7 src8 src9 src10 src11 src12 src13 src14 src15 src16 src17 src18 src19 src20 src21 src22 src23 src24 src25 src26 src27 src28 src29 src30
  exact shapes beforeBatch0 beforeBatch1 beforeBatch2 beforeBatch3 beforeBatch4 beforeBatch5 beforeBatch6 beforeBatch7 beforeBatch8 beforeBatch9 beforeBatch10 beforeBatch11 beforeBatch12 beforeBatch13 beforeBatch14 beforeBatch15 beforeBatch16 beforeBatch17 beforeBatch18 beforeBatch19 beforeBatch20 beforeBatch21 beforeBatch22 beforeBatch23 beforeBatch24 beforeBatch25 beforeBatch26 beforeBatch27 beforeBatch28 beforeBatch29 beforeBatch30
theorem s1 : before.drop 80 = src1 :=
  T17.Rank.Filtered.skip beforeBatch0 src1 s0 (by decide +kernel)
theorem s2 : before.drop 160 = src2 :=
  T17.Rank.Filtered.skip beforeBatch1 src2 s1 (by decide +kernel)
theorem s3 : before.drop 240 = src3 :=
  T17.Rank.Filtered.skip beforeBatch2 src3 s2 (by decide +kernel)
theorem s4 : before.drop 320 = src4 :=
  T17.Rank.Filtered.skip beforeBatch3 src4 s3 (by decide +kernel)
theorem s5 : before.drop 400 = src5 :=
  T17.Rank.Filtered.skip beforeBatch4 src5 s4 (by decide +kernel)
theorem s6 : before.drop 480 = src6 :=
  T17.Rank.Filtered.skip beforeBatch5 src6 s5 (by decide +kernel)
theorem s7 : before.drop 560 = src7 :=
  T17.Rank.Filtered.skip beforeBatch6 src7 s6 (by decide +kernel)
theorem s8 : before.drop 640 = src8 :=
  T17.Rank.Filtered.skip beforeBatch7 src8 s7 (by decide +kernel)
theorem s9 : before.drop 720 = src9 :=
  T17.Rank.Filtered.skip beforeBatch8 src9 s8 (by decide +kernel)
theorem s10 : before.drop 800 = src10 :=
  T17.Rank.Filtered.skip beforeBatch9 src10 s9 (by decide +kernel)
theorem s11 : before.drop 880 = src11 :=
  T17.Rank.Filtered.skip beforeBatch10 src11 s10 (by decide +kernel)
theorem s12 : before.drop 960 = src12 :=
  T17.Rank.Filtered.skip beforeBatch11 src12 s11 (by decide +kernel)
theorem s13 : before.drop 1040 = src13 :=
  T17.Rank.Filtered.skip beforeBatch12 src13 s12 (by decide +kernel)
theorem s14 : before.drop 1120 = src14 :=
  T17.Rank.Filtered.skip beforeBatch13 src14 s13 (by decide +kernel)
theorem s15 : before.drop 1200 = src15 :=
  T17.Rank.Filtered.skip beforeBatch14 src15 s14 (by decide +kernel)
theorem s16 : before.drop 1280 = src16 :=
  T17.Rank.Filtered.skip beforeBatch15 src16 s15 (by decide +kernel)
theorem s17 : before.drop 1360 = src17 :=
  T17.Rank.Filtered.skip beforeBatch16 src17 s16 (by decide +kernel)
theorem s18 : before.drop 1440 = src18 :=
  T17.Rank.Filtered.skip beforeBatch17 src18 s17 (by decide +kernel)
theorem s19 : before.drop 1520 = src19 :=
  T17.Rank.Filtered.skip beforeBatch18 src19 s18 (by decide +kernel)
theorem s20 : before.drop 1600 = src20 :=
  T17.Rank.Filtered.skip beforeBatch19 src20 s19 (by decide +kernel)
theorem s21 : before.drop 1680 = src21 :=
  T17.Rank.Filtered.skip beforeBatch20 src21 s20 (by decide +kernel)
theorem s22 : before.drop 1760 = src22 :=
  T17.Rank.Filtered.skip beforeBatch21 src22 s21 (by decide +kernel)
theorem s23 : before.drop 1840 = src23 :=
  T17.Rank.Filtered.skip beforeBatch22 src23 s22 (by decide +kernel)
theorem s24 : before.drop 1920 = src24 :=
  T17.Rank.Filtered.skip beforeBatch23 src24 s23 (by decide +kernel)
theorem s25 : before.drop 2000 = src25 :=
  T17.Rank.Filtered.skip beforeBatch24 src25 s24 (by decide +kernel)
theorem s26 : before.drop 2080 = src26 :=
  T17.Rank.Filtered.skip beforeBatch25 src26 s25 (by decide +kernel)
theorem s27 : before.drop 2160 = src27 :=
  T17.Rank.Filtered.skip beforeBatch26 src27 s26 (by decide +kernel)
theorem s28 : before.drop 2240 = src28 :=
  T17.Rank.Filtered.skip beforeBatch27 src28 s27 (by decide +kernel)
theorem s29 : before.drop 2320 = src29 :=
  T17.Rank.Filtered.skip beforeBatch28 src29 s28 (by decide +kernel)
theorem s30 : before.drop 2400 = src30 :=
  T17.Rank.Filtered.skip beforeBatch29 src30 s29 (by decide +kernel)

def dst8 : Input := Keys3.afterBatch8
def dst7 : Input := Keys3.afterBatch7 ++ dst8
def dst6 : Input := Keys3.afterBatch6 ++ dst7
def dst5 : Input := Keys3.afterBatch5 ++ dst6
def dst4 : Input := Keys3.afterBatch4 ++ dst5
def dst3 : Input := Keys3.afterBatch3 ++ dst4
def dst2 : Input := Keys3.afterBatch2 ++ dst3
def dst1 : Input := Keys3.afterBatch1 ++ dst2
def dst0 : Input := Keys3.afterBatch0 ++ dst1
private theorem shapet (h0 h1 h2 h3 h4 h5 h6 h7 h8 : Input) :
  h0 ++ h1 ++ h2 ++ h3 ++ h4 ++ h5 ++ h6 ++ h7 ++ h8 =
  h0 ++ (h1 ++ (h2 ++ (h3 ++ (h4 ++ (h5 ++ (h6 ++ (h7 ++ (h8)))))))) := by
  simp only [List.append_assoc]
theorem t0 : Keys3.after.drop 0 = dst0 := by
  rw [List.drop_zero]
  unfold Keys3.after dst0 dst1 dst2 dst3 dst4 dst5 dst6 dst7 dst8
  exact shapet Keys3.afterBatch0 Keys3.afterBatch1 Keys3.afterBatch2 Keys3.afterBatch3 Keys3.afterBatch4 Keys3.afterBatch5 Keys3.afterBatch6 Keys3.afterBatch7 Keys3.afterBatch8
theorem t1 : Keys3.after.drop 80 = dst1 :=
  T17.Rank.Filtered.skip Keys3.afterBatch0 dst1 t0 (by decide +kernel)
theorem t2 : Keys3.after.drop 160 = dst2 :=
  T17.Rank.Filtered.skip Keys3.afterBatch1 dst2 t1 (by decide +kernel)
theorem t3 : Keys3.after.drop 240 = dst3 :=
  T17.Rank.Filtered.skip Keys3.afterBatch2 dst3 t2 (by decide +kernel)
theorem t4 : Keys3.after.drop 320 = dst4 :=
  T17.Rank.Filtered.skip Keys3.afterBatch3 dst4 t3 (by decide +kernel)
theorem t5 : Keys3.after.drop 400 = dst5 :=
  T17.Rank.Filtered.skip Keys3.afterBatch4 dst5 t4 (by decide +kernel)
theorem t6 : Keys3.after.drop 480 = dst6 :=
  T17.Rank.Filtered.skip Keys3.afterBatch5 dst6 t5 (by decide +kernel)
theorem t7 : Keys3.after.drop 560 = dst7 :=
  T17.Rank.Filtered.skip Keys3.afterBatch6 dst7 t6 (by decide +kernel)
theorem t8 : Keys3.after.drop 640 = dst8 :=
  T17.Rank.Filtered.skip Keys3.afterBatch7 dst8 t7 (by decide +kernel)
end T17.Rank.Filtered.D3.Cuts
