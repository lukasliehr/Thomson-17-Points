import T17.Screen5Data
import T17.RankDomains

/-! Exact graph-to-grid code for the shared C10 root types. -/
namespace T17.Screen5
open Labels

def select (strong : Bool) (q : ℕ) (i j : Fin 17) : ℕ :=
  let n := Rank.common q i j
  if edge q i j then n else if strong && Nat.beq n 1 then 10 else 3+n

def InDomain (strong : Bool) (q : ℕ) (Y : Config) : Prop :=
  ∀ i j : Fin 17, i < j →
    (interval (Fin.ofNat 11 (select strong q i j))).Mem (gram Y i j)

def Tests (strong : Bool) (q slots : ℕ) : Prop :=
  ∀ i j : Fin 17, i < j →
    let k := CAP.slot 4 slots (Packed.index i j).val
    k < 11 ∧ k = select strong q i j

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem index_unpair : ∀ p : Trees.Pair, (Packed.unpair p).1 < (Packed.unpair p).2 ∧
    Packed.index (Packed.unpair p).1 (Packed.unpair p).2 = p := by decide +kernel

theorem lookup {strong q slots} (h : Tests strong q slots) (p : Trees.Pair) :
    CAP.slot 4 slots p.val < 11 ∧ CAP.slot 4 slots p.val =
      select strong q (Packed.unpair p).1 (Packed.unpair p).2 :=
  by simpa only [(index_unpair p).2] using h _ _ (index_unpair p).1

end T17.Screen5

