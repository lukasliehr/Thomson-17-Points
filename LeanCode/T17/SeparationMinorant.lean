import CAP.UniPos.PolySound
noncomputable section
namespace T17.Separation

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


open CAP.UniPos

def initialH (x : ℝ) : ℝ := ((1853633476872221/2621440000000000)*x^0 + (905229352322499/2560000000000000)*x^1 + (10836179261314359/40960000000000000)*x^2 + (108755020947487/512000000000000)*x^3 + (2589410626742611/16384000000000000)*x^4 + (5932729839519/256000000000000)*x^5 + (-6348446127790767/40960000000000000)*x^6 + (337434397789203/256000000000000)*x^7 + (127390311655626591/32768000000000000)*x^8 + (-1060059006421701/512000000000000)*x^9 + (-454474712147005407/40960000000000000)*x^10 + (2561099694043527/2560000000000000)*x^11 + (46938295339512759/3276800000000000)*x^12 + (-14958357855449121/1638400000000000)*x^14 + (154569697839640917/65536000000000000)*x^16)

namespace Base
def params : PParams := ⟨35, 68, 68, 401, 7, 0, 0⟩
def data : ℕ := 41725292493888366661085129055248323835230466193159264002431576772313837704343973162462181272808467629680990974446555417644000326431753359534273973581438416885012778098850964243178484730668905926399914808740543550016094530832831030765655391208629618961221714960541888233645774657682137678937876988077852537342899480510840644318796744494813697559846237686406664993497534026823419156760348030359760728762804940830269191837525459411409903055028053751168493823402975088244021056173823504349879021247454445966855378666590487793024456885973777152011310594208947243867220207198204747702567183155047908711521994701804744071921616683276707178063887873430047543542885011371697161213009752197077684617283483727744681883009256115503746123141440382976
def cuts : List ℕ := [32, 48, 56, 58, 60, 64, 80, 88, 96, 104, 112, 116, 120, 122, 123, 124, 128]
theorem valid : checkPoly params data 0 cuts = true := by decide +kernel
theorem bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ pEvalG params data x :=
  (checkPoly_sound params data 0 cuts valid x
    (by simpa [params] using h0)
    (h1.trans (by norm_num [params, show lastCut 0 cuts = 128 by rfl]))).1

theorem coef0 : coefZG params data 0 = 2500000000000 := by decide +kernel
theorem coef1 : coefZG params data 1 = -10786005008668 := by decide +kernel
theorem coef2 : coefZG params data 2 = 0 := by decide +kernel
theorem coef3 : coefZG params data 3 = 48929799466252 := by decide +kernel
theorem coef4 : coefZG params data 4 = 0 := by decide +kernel
theorem coef5 : coefZG params data 5 = -301990879691298 := by decide +kernel
theorem coef6 : coefZG params data 6 = 0 := by decide +kernel
theorem coef7 : coefZG params data 7 = 2815882374093630 := by decide +kernel
theorem coef8 : coefZG params data 8 = 0 := by decide +kernel
theorem coef9 : coefZG params data 9 = -23966070972986135 := by decide +kernel
theorem coef10 : coefZG params data 10 = 0 := by decide +kernel
theorem coef11 : coefZG params data 11 = 163012402122009048 := by decide +kernel
theorem coef12 : coefZG params data 12 = 0 := by decide +kernel
theorem coef13 : coefZG params data 13 = -890301052442345544 := by decide +kernel
theorem coef14 : coefZG params data 14 = 0 := by decide +kernel
theorem coef15 : coefZG params data 15 = 3807748797276429720 := by decide +kernel
theorem coef16 : coefZG params data 16 = 0 := by decide +kernel
theorem coef17 : coefZG params data 17 = -12389310311362801245 := by decide +kernel
theorem coef18 : coefZG params data 18 = 0 := by decide +kernel
theorem coef19 : coefZG params data 19 = 30200753560039915710 := by decide +kernel
theorem coef20 : coefZG params data 20 = 0 := by decide +kernel
theorem coef21 : coefZG params data 21 = -54751100605486402260 := by decide +kernel
theorem coef22 : coefZG params data 22 = 0 := by decide +kernel
theorem coef23 : coefZG params data 23 = 73233985128416078148 := by decide +kernel
theorem coef24 : coefZG params data 24 = 0 := by decide +kernel
theorem coef25 : coefZG params data 25 = -71189747931594351150 := by decide +kernel
theorem coef26 : coefZG params data 26 = 0 := by decide +kernel
theorem coef27 : coefZG params data 27 = 48863968994467128600 := by decide +kernel
theorem coef28 : coefZG params data 28 = 0 := by decide +kernel
theorem coef29 : coefZG params data 29 = -22437536783173681500 := by decide +kernel
theorem coef30 : coefZG params data 30 = 0 := by decide +kernel
theorem coef31 : coefZG params data 31 = 6182787913585636680 := by decide +kernel
theorem coef32 : coefZG params data 32 = 0 := by decide +kernel
theorem coef33 : coefZG params data 33 = -772848489198204585 := by decide +kernel
theorem coef34 : coefZG params data 34 = 0 := by decide +kernel
theorem coef35 : coefZG params data 35 = 0 := by decide +kernel

theorem identity (x : ℝ) : pEvalG params data x =
    2500000000000 * (1 - (2 * x) * (initialH (1 - (2 * x)^2 / 2) + 0)) := by
  simp only [pEvalG, show params.n = 35 by rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    coef0, coef1, coef2, coef3, coef4, coef5, coef6, coef7, coef8, coef9, coef10, coef11, coef12, coef13, coef14, coef15, coef16, coef17, coef18, coef19, coef20, coef21, coef22, coef23, coef24, coef25, coef26, coef27, coef28, coef29, coef30, coef31, coef32, coef33, coef34, coef35]
  norm_num [initialH]
  ring

theorem proven {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (2 * x) * (initialH (1 - (2 * x)^2 / 2) + 0) ≤ 1 :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_right ((identity x) ▸ bound h0 h1)
    (by norm_num : (0:ℝ) < 2500000000000))

end Base

namespace Near
def params : PParams := ⟨35, 151, 151, 225, 0, 0, 0⟩
def data : ℕ := 12532174508664824195310648662005141382794946751397910167403542557900660697155240176266063532367455667405857008170324806576346848351347203691869347997337699304514823055585627091549807989544000571882623958845421850613811508013431572752328433511224342295686214266185326611176786139846832401722288847675003684379118850497708820638664592235485897512676243720092886922812431672282664236015777048680805510363623002641459252416308281383082609320714885330154017774425576933991187729277527884683375266946764649662898735189511096290579866417899221328419910542211557790726925379212032327883122373909591383886008219670330864318165698275127902914493646667552036587227410673816686920614522779442511322566871429210847763120483027973578702118978172699246610207614749488865337646901944469507612971756422994216856278441222072997370605902315497414037044916290947654217853021337384041981051797380737789678008264599179640359022276724107812973678884484460432711612496498938035306483507014331148504389233343994337498434175585034139854934917386482688161377704185504644740181514926546847635279697342996163215699956415445216163537462548150768616407597095596939754257998687930775039535781630156584437251022668109351807192048015611225037596511283556527011937002691745228652606786880335064607683162371806879477545212984900400116905916538278051005228534405437604338372586863149063848530266791393236482860530791127725721747586090836116107083550681377044688507436134697097050510168898241865519885264619077222150556676388376811108755541629359327595303021567285194104137238771449034736253226914577060046690204034935618459269081755752706501395958234742718871994467606331392
def cuts : List ℕ := [1]
theorem valid : checkPoly params data 0 cuts = true := by decide +kernel
theorem bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ pEvalG params data x :=
  (checkPoly_sound params data 0 cuts valid x
    (by simpa [params] using h0)
    (by simpa [params, show lastCut 0 cuts = 1 by rfl] using h1)).1

theorem coef0 : coefZG params data 0 = 500000000000000000000000000000000000000000000 := by decide +kernel
theorem coef1 : coefZG params data 1 = -683968302694110000000000000000000000000000000 := by decide +kernel
theorem coef2 : coefZG params data 2 = 0 := by decide +kernel
theorem coef3 : coefZG params data 3 = 264220917117760800000000000000000000000000000 := by decide +kernel
theorem coef4 : coefZG params data 4 = 0 := by decide +kernel
theorem coef5 : coefZG params data 5 = -146767567529970828000000000000000000000000000 := by decide +kernel
theorem coef6 : coefZG params data 6 = 0 := by decide +kernel
theorem coef7 : coefZG params data 7 = 123166695042855376200000000000000000000000000 := by decide +kernel
theorem coef8 : coefZG params data 8 = 0 := by decide +kernel
theorem coef9 : coefZG params data 9 = -94344834992257219041000000000000000000000000 := by decide +kernel
theorem coef10 : coefZG params data 10 = 0 := by decide +kernel
theorem coef11 : coefZG params data 11 = 57754315997415073652112000000000000000000000 := by decide +kernel
theorem coef12 : coefZG params data 12 = 0 := by decide +kernel
theorem coef13 : coefZG params data 13 = -28388548896660753494934240000000000000000000 := by decide +kernel
theorem coef14 : coefZG params data 14 = 0 := by decide +kernel
theorem coef15 : coefZG params data 15 = 10927406674296268668863208000000000000000000 := by decide +kernel
theorem coef16 : coefZG params data 16 = 0 := by decide +kernel
theorem coef17 : coefZG params data 17 = -3199915106133945809831805870000000000000000 := by decide +kernel
theorem coef18 : coefZG params data 18 = 0 := by decide +kernel
theorem coef19 : coefZG params data 19 = 702023442743949300233218931400000000000000 := by decide +kernel
theorem coef20 : coefZG params data 20 = 0 := by decide +kernel
theorem coef21 : coefZG params data 21 = -114543170117274985450667487756000000000000 := by decide +kernel
theorem coef22 : coefZG params data 22 = 0 := by decide +kernel
theorem coef23 : coefZG params data 23 = 13788960316316666808698341944792000000000 := by decide +kernel
theorem coef24 : coefZG params data 24 = 0 := by decide +kernel
theorem coef25 : coefZG params data 25 = -1206365250631165265436746958189000000000 := by decide +kernel
theorem coef26 : coefZG params data 26 = 0 := by decide +kernel
theorem coef27 : coefZG params data 27 = 74523391814138256634080699665640000000 := by decide +kernel
theorem coef28 : coefZG params data 28 = 0 := by decide +kernel
theorem coef29 : coefZG params data 29 = -3079793233135305503755375853529000000 := by decide +kernel
theorem coef30 : coefZG params data 30 = 0 := by decide +kernel
theorem coef31 : coefZG params data 31 = 76378872181755576493133321167519200 := by decide +kernel
theorem coef32 : coefZG params data 32 = 0 := by decide +kernel
theorem coef33 : coefZG params data 33 = -859262312044750235547749863134591 := by decide +kernel
theorem coef34 : coefZG params data 34 = 0 := by decide +kernel
theorem coef35 : coefZG params data 35 = 0 := by decide +kernel

theorem identity (x : ℝ) : pEvalG params data x =
    500000000000000000000000000000000000000000000 * (1 - ((3/5) * x) * (initialH (1 - ((3/5) * x)^2 / 2) + (1226933405801/10000000000000))) := by
  simp only [pEvalG, show params.n = 35 by rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    coef0, coef1, coef2, coef3, coef4, coef5, coef6, coef7, coef8, coef9, coef10, coef11, coef12, coef13, coef14, coef15, coef16, coef17, coef18, coef19, coef20, coef21, coef22, coef23, coef24, coef25, coef26, coef27, coef28, coef29, coef30, coef31, coef32, coef33, coef34, coef35]
  norm_num [initialH]
  ring

theorem proven {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ((3/5) * x) * (initialH (1 - ((3/5) * x)^2 / 2) + (1226933405801/10000000000000)) ≤ 1 :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_right ((identity x) ▸ bound h0 h1)
    (by norm_num : (0:ℝ) < 500000000000000000000000000000000000000000000))

end Near

end T17.Separation
