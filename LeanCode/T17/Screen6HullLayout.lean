import T17.MapHullClose

/-! Fast fixed address checks for the six branch intervals. All packed
adjacency and degree words are evaluated once at each hull root. -/
noncomputable section
namespace T17.Maps.Walk.Hull.Quick
open CAP Labels
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

def xs := 0x7b9cd6b58c6316b5ad6a5294a525294a529421084210839ce739ce7398c6318c6318c5294a5294a52948421084210842106318c6318c6318c621084210842108421042108421084210842100000000000000000000
def ys := 0x841f07ba0f7360f735907b9ac5c1ee6b16a83dcd62d4983dcd62d49441ee6b16a4a0f07b9ac5a92839a0f7358b525073160f7358b52507314907b9ac5a928398a41c1ee6b16a4a0e62906283dcd62d4941cc520c41

theorem index : ∀ i j : Vertex, i < j →
    let k := (Packed.index i j).val
    slot 5 xs k = i.val ∧ slot 5 ys k = j.val := by decide +kernel

def terms (op : Bool → Bool → Bool) (f : ℕ → ℕ → ℕ → Bool) :=
    (op (f 135 15 16)
    (op (f 134 14 16)
    (op (f 133 14 15)
    (op (f 132 13 16)
    (op (f 131 13 15)
    (op (f 130 13 14)
    (op (f 129 12 16)
    (op (f 128 12 15)
    (op (f 127 12 14)
    (op (f 126 12 13)
    (op (f 125 11 16)
    (op (f 124 11 15)
    (op (f 123 11 14)
    (op (f 122 11 13)
    (op (f 121 11 12)
    (op (f 120 10 16)
    (op (f 119 10 15)
    (op (f 118 10 14)
    (op (f 117 10 13)
    (op (f 116 10 12)
    (op (f 115 10 11)
    (op (f 114 9 16)
    (op (f 113 9 15)
    (op (f 112 9 14)
    (op (f 111 9 13)
    (op (f 110 9 12)
    (op (f 109 9 11)
    (op (f 108 9 10)
    (op (f 107 8 16)
    (op (f 106 8 15)
    (op (f 105 8 14)
    (op (f 104 8 13)
    (op (f 103 8 12)
    (op (f 102 8 11)
    (op (f 101 8 10)
    (op (f 100 8 9)
    (op (f 99 7 16)
    (op (f 98 7 15)
    (op (f 97 7 14)
    (op (f 96 7 13)
    (op (f 95 7 12)
    (op (f 94 7 11)
    (op (f 93 7 10)
    (op (f 92 7 9)
    (op (f 91 7 8)
    (op (f 90 6 16)
    (op (f 89 6 15)
    (op (f 88 6 14)
    (op (f 87 6 13)
    (op (f 86 6 12)
    (op (f 85 6 11)
    (op (f 84 6 10)
    (op (f 83 6 9)
    (op (f 82 6 8)
    (op (f 81 6 7)
    (op (f 80 5 16)
    (op (f 79 5 15)
    (op (f 78 5 14)
    (op (f 77 5 13)
    (op (f 76 5 12)
    (op (f 75 5 11)
    (op (f 74 5 10)
    (op (f 73 5 9)
    (op (f 72 5 8)
    (op (f 71 5 7)
    (op (f 70 5 6)
    (op (f 69 4 16)
    (op (f 68 4 15)
    (op (f 67 4 14)
    (op (f 66 4 13)
    (op (f 65 4 12)
    (op (f 64 4 11)
    (op (f 63 4 10)
    (op (f 62 4 9)
    (op (f 61 4 8)
    (op (f 60 4 7)
    (op (f 59 4 6)
    (op (f 58 4 5)
    (op (f 57 3 16)
    (op (f 56 3 15)
    (op (f 55 3 14)
    (op (f 54 3 13)
    (op (f 53 3 12)
    (op (f 52 3 11)
    (op (f 51 3 10)
    (op (f 50 3 9)
    (op (f 49 3 8)
    (op (f 48 3 7)
    (op (f 47 3 6)
    (op (f 46 3 5)
    (op (f 45 3 4)
    (op (f 44 2 16)
    (op (f 43 2 15)
    (op (f 42 2 14)
    (op (f 41 2 13)
    (op (f 40 2 12)
    (op (f 39 2 11)
    (op (f 38 2 10)
    (op (f 37 2 9)
    (op (f 36 2 8)
    (op (f 35 2 7)
    (op (f 34 2 6)
    (op (f 33 2 5)
    (op (f 32 2 4)
    (op (f 31 2 3)
    (op (f 30 1 16)
    (op (f 29 1 15)
    (op (f 28 1 14)
    (op (f 27 1 13)
    (op (f 26 1 12)
    (op (f 25 1 11)
    (op (f 24 1 10)
    (op (f 23 1 9)
    (op (f 22 1 8)
    (op (f 21 1 7)
    (op (f 20 1 6)
    (op (f 19 1 5)
    (op (f 18 1 4)
    (op (f 17 1 3)
    (op (f 16 1 2)
    (op (f 15 0 16)
    (op (f 14 0 15)
    (op (f 13 0 14)
    (op (f 12 0 13)
    (op (f 11 0 12)
    (op (f 10 0 11)
    (op (f 9 0 10)
    (op (f 8 0 9)
    (op (f 7 0 8)
    (op (f 6 0 7)
    (op (f 5 0 6)
    (op (f 4 0 5)
    (op (f 3 0 4)
    (op (f 2 0 3)
    (op (f 1 0 2)
    (op (f 0 0 1)
    true))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def loop (op : Bool → Bool → Bool) (f : ℕ → ℕ → ℕ → Bool) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true fun i h => op (f i (slot 5 xs i) (slot 5 ys i)) h

theorem terms_eq (op : Bool → Bool → Bool) (f : ℕ → ℕ → ℕ → Bool) :
    terms op f = loop op f 136 := rfl

def entry (s m deg k i j : ℕ) : Bool :=
  let common := Nat.land (slot 17 m i) (slot 17 m j)
  let e := Nat.beq (Nat.land (Nat.shiftRight m (Nat.add (Nat.mul 17 i) j)) 1) 1
  let tight := Nat.blt (slot 5 deg i) 5 || Nat.blt (slot 5 deg j) 5
  frcN (countWord common) fun n => Nat.beq (slot 4 s k) (code e n tight)

def check (S : State) (s : ℕ) : Bool :=
  frcN S.M fun m => frcN S.deg fun d => frcN s fun z => terms Bool.and (entry z m d)

theorem unforce (x y z : ℕ) (f : ℕ → ℕ → ℕ → Bool) :
    (frcN x fun a => frcN y fun b => frcN z (f a b)) = f x y z := rfl

theorem lookup {f : ℕ → ℕ → ℕ → Bool} (h : terms Bool.and f = true)
    (i j : Vertex) (hij : i < j) : f (Packed.index i j).val i.val j.val = true :=
  let k := (Packed.index i j).val
  let g := fun p => f p (slot 5 xs p) (slot 5 ys p)
  have hg : CAP.Enum.allBelow g 136 = true := (terms_eq Bool.and f).symm.trans h
  let ⟨hx,hy⟩ := index i j hij
  (congrArg₂ (f k) hx hy).symm.trans
    ((CAP.Enum.allBelow_iff g 136).mp hg k (Packed.index i j).isLt)

theorem pair_ok (S : State) (s : ℕ) (i j : Vertex) :
    entry s S.M S.deg (Packed.index i j).val i.val j.val =
      Nat.beq (slot 4 s (Packed.index i j).val) (domain S i j) :=
  Fast.force (countWord (commonMask S.M i j))
    (fun n => Nat.beq (slot 4 s (Packed.index i j).val)
      (code (adjacent S.M i j) n (Nat.blt (S.degAt i) 5 || Nat.blt (S.degAt j) 5)))

theorem all_pairs {f : Vertex → Vertex → Bool} (h : ∀ i j, f i j = true) :
    Labels.allPairs f = true :=
  (CAP.Enum.allBelow_iff _ 17).mpr fun i _ =>
    (CAP.Enum.allBelow_iff _ 17).mpr fun j _ => h (vertex i) (vertex j)

theorem sound {S : State} {s : ℕ} (h : check S s = true) : layout S s = true :=
  let hm := (unforce S.M S.deg s (fun m d z => terms Bool.and (entry z m d))).symm.trans h
  all_pairs fun i j =>
    if hij : Nat.blt i.val j.val = true then
      (if_pos hij).trans ((pair_ok S s i j).symm.trans
        (lookup (f := entry s S.M S.deg) hm i j (Nat.blt_eq.mp hij)))
    else if_neg hij

def test (S : State) (s w : ℕ) :=
  check S s && PriceHull.FastRoot.check ⟨s,[.price w]⟩

theorem exact_test {S : State} {s w : ℕ} (h : test S s w = true) : Hull.test S s w = true :=
  let ⟨hl,hp⟩ := Bool.and_eq_true_iff.mp h
  Bool.and_eq_true_iff.mpr ⟨sound hl,hp⟩

theorem finish {C : Cell} {ts : List Graph} {k s w : ℕ} (h : test C.state s w = true) :
    LocalBy ts k C := Hull.finish (exact_test h)

end T17.Maps.Walk.Hull.Quick
#print axioms T17.Maps.Walk.Hull.Quick.finish
