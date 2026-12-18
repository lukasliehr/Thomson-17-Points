import T17.MapHullShape
noncomputable section
open CAP T17.Labels T17.Drawing T17.V34Batch
namespace T17.Maps.Walk.Hull

/-! A table of six possible shared root domains. Edges whose status
can change are loosened to include the two-common-neighbor nonedge
case. Nonedges can only lose common neighbors. -/

def code (e : Bool) (c : ℕ) (tight : Bool) :=
  if e then
    if Nat.beq c 0 then 8 else if tight || Nat.blt c 2 then 7 else 9
  else if Nat.beq c 0 then 3 else if Nat.beq c 1 then 2 else 1

def domain (S : State) (i j : Vertex) : ℕ :=
  code (adjacent S.M i j) (countWord (commonMask S.M i j))
    (Nat.blt (S.degAt i) 5 || Nat.blt (S.degAt j) 5)

def inside (a b : Interval) :=
  0 < a.m ∧ 0 < a.n ∧ 0 < b.m ∧ 0 < b.n ∧ b.l * a.m ≤ a.l * b.m ∧ a.h * b.n ≤ b.h * a.n

instance (a b : Interval) : Decidable (inside a b) := by unfold inside; infer_instance

theorem inside_mem {a b : Interval} {t : ℝ} (hi : inside a b) (ha : a.Mem t) : b.Mem t := by
  obtain ⟨am,an,bm,bn,h1,h2⟩ := hi
  exact ⟨((div_le_div_iff₀ (Int.cast_pos.mpr bm) (Int.cast_pos.mpr am)).mpr
    (by exact_mod_cast h1)).trans ha.1, ha.2.trans
      ((div_le_div_iff₀ (Int.cast_pos.mpr an) (Int.cast_pos.mpr bn)).mpr (by exact_mod_cast h2))⟩

def original (e : Bool) (n : ℕ) :=
  if e then n else if Nat.beq n 1 then 10 else 3+n

set_option maxHeartbeats 4000000 in
theorem covers_table :
    ∀ e t f : Bool, ∀ c : Fin 3, ∀ n : Fin 7,
      (f = true → e = true ∧ n.val ≤ 2) →
      (e = true → f = false → t = false ∧ 2 ≤ n.val) →
      min 2 n.val ≤ c.val →
      inside (Screen5.interval (Fin.ofNat 11 (original f n.val)))
        (PriceHull.interval (Fin.ofNat 11 (code e c.val t))) :=
  by decide +kernel

theorem clamp (e t : Bool) (c : ℕ) :
    code e (min 2 c) t = code e c t := by
  simp only [code,Nat.beq_eq,Nat.blt_eq,Bool.or_eq_true]
  split_ifs <;> first | rfl | omega | grind

variable {A T : Atlas} {p : Equiv.Perm Vertex} {S : State} {n : ℕ} {q : Graph}

theorem covers_pair (h : TrueAt S T p) (path : T.Reverse A n) (r : Reads A q p)
    (valid : Rank.ValidCounts q) (i j : Vertex) (ij : i < j) :
    inside (Screen5.interval (Fin.ofNat 11 (Screen5.select true q i j)))
      (PriceHull.interval (Fin.ofNat 11 (domain S i j))) := by
  let c := countWord (commonMask S.M i j)
  let f := edge q i j
  let e := adjacent S.M i j
  let t := Nat.blt (S.degAt i) 5 || Nat.blt (S.degAt j) 5
  have hs : Rank.common q i j < 7 := Nat.lt_succ_of_le
    ((Rank.common_le q i j).trans (valid.deg i).2)
  obtain ⟨hb,hf,ho⟩ := bounds h path r i j
  have he : e = true → f = false → t = false ∧ 2 ≤ Rank.common q i j := by
    intro he hz
    obtain ⟨hi,hj,hc⟩ := ho he hz
    exact ⟨Bool.eq_false_iff.mpr (fun b => (Bool.or_eq_true_iff.mp b).elim
      (fun x => (Nat.blt_eq.mp x).not_ge hi) (fun x => (Nat.blt_eq.mp x).not_ge hj)),hc⟩
  have hz := covers_table e t f ⟨min 2 c,by omega⟩ ⟨Rank.common q i j,hs⟩
    (fun hf' => ⟨hf hf',valid.adj i j ij hf'⟩) he (min_le_min_left _ hb)
  change inside (Screen5.interval (Fin.ofNat 11 (original f (Rank.common q i j))))
    (PriceHull.interval (Fin.ofNat 11 (code e (min 2 c) t))) at hz
  rw [clamp] at hz
  exact hz

def layout (S : State) (slots : ℕ) := Labels.allPairs fun i j =>
  if Nat.blt i.val j.val then Nat.beq (slot 4 slots (Packed.index i j).val) (domain S i j)
  else true

theorem domain_valid {slots : ℕ} {Y : Config} (h : TrueAt S T p) (path : T.Reverse A n)
    (r : Reads A q p) (valid : Rank.ValidCounts q) (hp : Screen5.Pass Y q)
    (hl : layout S slots = true) : PriceHull.InDomain slots Y := by
  intro i j ij
  have hit := Labels.allPairs_sound hl i j
  have ho : slot 4 slots (Packed.index i j).val = domain S i j :=
    Nat.eq_of_beq_eq_true ((if_pos (Nat.blt_eq.mpr (show i.val < j.val from ij))).symm.trans hit)
  rw [ho]
  exact inside_mem (covers_pair h path r valid i j ij) (hp true i j ij)

end T17.Maps.Walk.Hull
#print axioms T17.Maps.Walk.Hull.domain_valid
