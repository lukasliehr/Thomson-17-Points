import T17.MapWalkLedger
import T17.MapWalkSliceT0
import T17.MapWalkSliceT1
import T17.MapWalkSliceT2
import T17.MapWalkSliceT3
import T17.MapWalkSliceT4
import T17.MapWalkSliceT5
import T17.MapWalkSliceT6
import T17.MapWalkSliceT7
import T17.MapWalkSliceT8
import T17.MapWalkSliceT9
import T17.MapWalkSliceT10
import T17.MapWalkSliceT11
import T17.MapWalkSliceT12
import T17.MapWalkSliceT13
import T17.MapWalkSliceT14
import T17.MapWalkSliceT15
import T17.MapWalkSliceT16
import T17.MapWalkSliceT17
import T17.MapWalkSliceT18
import T17.MapWalkSliceT19
import T17.MapWalkSliceT20
import T17.MapWalkSliceT21
import T17.MapWalkSliceT22
import T17.MapWalkSliceT23
import T17.MapWalkSliceT24
import T17.MapWalkSliceT25
import T17.MapWalkSliceT26
import T17.MapWalkSliceT27
import T17.MapWalkSliceT28
import T17.MapWalkSliceT29
import T17.MapWalkSliceT30
import T17.MapWalkSliceT31
import T17.MapWalkSliceT32
import T17.MapWalkSliceT33
import T17.MapWalkSliceT34
import T17.MapWalkSliceT35
import T17.MapWalkSliceT36
import T17.MapWalkSliceT37
import T17.MapWalkSliceT38
import T17.MapWalkSliceT39
import T17.MapWalkSliceT40
import T17.MapWalkSliceT41
import T17.MapWalkSliceT42
import T17.MapWalkSliceT43
import T17.MapWalkSliceT44
import T17.MapWalkSliceT45
import T17.MapWalkSliceT46
import T17.MapWalkSliceT47
import T17.MapWalkSliceT48
import T17.MapWalkSliceT49
import T17.MapWalkSliceT50
import T17.MapWalkSliceT51
import T17.MapWalkSliceT52
import T17.MapWalkSliceT53
import T17.MapWalkSliceT54
import T17.MapWalkSliceT55
import T17.MapWalkSliceT56
import T17.MapWalkSliceT57
import T17.MapWalkSliceT58
import T17.MapWalkSliceT59
import T17.MapWalkSliceT60
import T17.MapWalkSliceT61
import T17.MapWalkSliceT62
import T17.MapWalkSliceT63
import T17.MapWalkSliceT64
import T17.MapWalkSliceT65
import T17.MapWalkSliceT66
import T17.MapWalkSliceT67
import T17.MapWalkSliceT68
import T17.MapWalkSliceT69
import T17.MapWalkSliceT70
import T17.MapWalkSliceT71
import T17.MapWalkSliceT72
import T17.MapWalkSliceT73
import T17.MapWalkSliceT74

/-! Exhaustive counted coverage for the Available reverse roots. -/
namespace T17.Maps.Walk
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def availableTable : List (Page Available) := [
  .next high0 kept0 active0 served0 trim0,
  .next high1 kept1 active1 served1 trim1,
  .next high2 kept2 active2 served2 trim2,
  .next high3 kept3 active3 served3 trim3,
  .next high4 kept4 active4 served4 trim4,
  .next high5 kept5 active5 served5 trim5,
  .next high6 kept6 active6 served6 trim6,
  .next high7 kept7 active7 served7 trim7,
  .next high8 kept8 active8 served8 trim8,
  .next high9 kept9 active9 served9 trim9,
  .next high10 kept10 active10 served10 trim10,
  .next high11 kept11 active11 served11 trim11,
  .next high12 kept12 active12 served12 trim12,
  .next high13 kept13 active13 served13 trim13,
  .next high14 kept14 active14 served14 trim14,
  .next high15 kept15 active15 served15 trim15,
  .next high16 kept16 active16 served16 trim16,
  .next high17 kept17 active17 served17 trim17,
  .next high18 kept18 active18 served18 trim18,
  .next high19 kept19 active19 served19 trim19,
  .next high20 kept20 active20 served20 trim20,
  .next high21 kept21 active21 served21 trim21,
  .next high22 kept22 active22 served22 trim22,
  .next high23 kept23 active23 served23 trim23,
  .next high24 kept24 active24 served24 trim24,
  .next high25 kept25 active25 served25 trim25,
  .next high26 kept26 active26 served26 trim26,
  .next high27 kept27 active27 served27 trim27,
  .next high28 kept28 active28 served28 trim28,
  .next high29 kept29 active29 served29 trim29,
  .next high30 kept30 active30 served30 trim30,
  .next high31 kept31 active31 served31 trim31,
  .next high32 kept32 active32 served32 trim32,
  .next high33 kept33 active33 served33 trim33,
  .next high34 kept34 active34 served34 trim34,
  .next high35 kept35 active35 served35 trim35,
  .next high36 kept36 active36 served36 trim36,
  .next high37 kept37 active37 served37 trim37,
  .next high38 kept38 active38 served38 trim38,
  .next high39 kept39 active39 served39 trim39,
  .next high40 kept40 active40 served40 trim40,
  .next high41 kept41 active41 served41 trim41,
  .next high42 kept42 active42 served42 trim42,
  .next high43 kept43 active43 served43 trim43,
  .next high44 kept44 active44 served44 trim44,
  .next high45 kept45 active45 served45 trim45,
  .next high46 kept46 active46 served46 trim46,
  .next high47 kept47 active47 served47 trim47,
  .next high48 kept48 active48 served48 trim48,
  .next high49 kept49 active49 served49 trim49,
  .next high50 kept50 active50 served50 trim50,
  .next high51 kept51 active51 served51 trim51,
  .next high52 kept52 active52 served52 trim52,
  .next high53 kept53 active53 served53 trim53,
  .next high54 kept54 active54 served54 trim54,
  .next high55 kept55 active55 served55 trim55,
  .next high56 kept56 active56 served56 trim56,
  .next high57 kept57 active57 served57 trim57,
  .next high58 kept58 active58 served58 trim58,
  .next high59 kept59 active59 served59 trim59,
  .next high60 kept60 active60 served60 trim60,
  .next high61 kept61 active61 served61 trim61,
  .next high62 kept62 active62 served62 trim62,
  .next high63 kept63 active63 served63 trim63,
  .next high64 kept64 active64 served64 trim64,
  .next high65 kept65 active65 served65 trim65,
  .next high66 kept66 active66 served66 trim66,
  .next high67 kept67 active67 served67 trim67,
  .next high68 kept68 active68 served68 trim68,
  .next high69 kept69 active69 served69 trim69,
  .next high70 kept70 active70 served70 trim70,
  .next high71 kept71 active71 served71 trim71,
  .next high72 kept72 active72 served72 trim72,
  .next high73 kept73 active73 served73 trim73,
  .next high74 kept74 active74 served74 trim74]

theorem availableTable_eq : availableTable.map Page.b = highBlocks := rfl

theorem availableTable_size : listedSize availableTable = 20228 := by decide +kernel

theorem availableTable_length : (listed availableTable).length = 20228 :=
  (listed_length _).trans availableTable_size

theorem availableTable_mem {g : Graph} (h : Available g) : g ∈ listed availableTable :=
  listed_mem availableTable_eq h.1.1 h

theorem availableTable_complete {ts : List Graph}
    (h : Reaches (fun g => g ∈ listed availableTable) ts) : Reaches Available ts :=
  fun _ hg => h _ (availableTable_mem hg)

end
end T17.Maps.Walk
#print axioms T17.Maps.Walk.availableTable_length
#print axioms T17.Maps.Walk.availableTable_complete
