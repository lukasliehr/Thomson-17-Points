import T17.MapRootHits
import T17.MapHigh0
import T17.MapHigh1
import T17.MapHigh2
import T17.MapHigh3
import T17.MapHigh4
import T17.MapHigh5
import T17.MapHigh6
open CAP.Enum
noncomputable section
namespace T17.Maps
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
def highBlocks : List HighBlock := [
  high0,
  high1,
  high2,
  high3,
  high4,
  high5,
  high6,
  high7,
  high8,
  high9,
  high10,
  high11,
  high12,
  high13,
  high14,
  high15,
  high16,
  high17,
  high18,
  high19,
  high20,
  high21,
  high22,
  high23,
  high24,
  high25,
  high26,
  high27,
  high28,
  high29,
  high30,
  high31,
  high32,
  high33,
  high34,
  high35,
  high36,
  high37,
  high38,
  high39,
  high40,
  high41,
  high42,
  high43,
  high44,
  high45,
  high46,
  high47,
  high48,
  high49,
  high50,
  high51,
  high52,
  high53,
  high54,
  high55,
  high56,
  high57,
  high58,
  high59,
  high60,
  high61,
  high62,
  high63,
  high64,
  high65,
  high66,
  high67,
  high68,
  high69,
  high70,
  high71,
  high72,
  high73,
  high74]

/-- All root records of tri17.bin, represented by the two checked sections.
    The large section carries a rejection vertex with each 138-bit graph. -/
def Root (g : Graph) := viable0.contains g ∨ ∃ B ∈ highBlocks, B.contains g

theorem counts : (highBlocks.map fun b => b.n * b.rows.length).sum = 150615 ∧
    150615 + prices0.length + bij0.length = 150845 := by decide +kernel

theorem initial_checked {g : Graph} (h : Root g) : Resolved front0 g := by
  rcases h with h|⟨B,_,hb⟩
  · exact viable0_lookup h
  · exact Or.inl (HighBlock.large hb)

theorem initial_transfer {g : Graph} {Y : Config} (h : Root g)
    (hd : ∀ i, Rank.degree g i ≤ 6) (ht : Three g)
    (hu : energy Y < U) (hh : Hist Y g) : Match front0 g :=
  (initial_checked h).lookup hd ht hu hh

end T17.Maps
#print axioms T17.Maps.initial_transfer
