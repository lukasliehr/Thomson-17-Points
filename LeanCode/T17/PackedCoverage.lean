import T17.PackedGrid
import T17.PackedCompact

/-! Compact ordinary and grouped price plans for any degree-five table.
A 4-bit selector per pair chooses a table. Each price record holds 272
6-bit box endpoints, 357 shifted 16-bit factors and 136 9-bit hints.
All bit fields are in least-significant-first order. -/
namespace T17.Fast.Catalog
open T17.Trees T17.Packed CAP
noncomputable section

def window (n : ℕ) := Nat.land n (mask 1632)
def factors (n : ℕ) := Fast.expand (Nat.land (Nat.shiftRight n 1632) (mask 5712))
def hints (n : ℕ) := Nat.shiftRight n 7344

def fee (u : Catalog) (n : ℕ) :=
  frcN (factors n) (Fast.rawCheck u.cols u.slots (window n) (hints n))

def good (u : Catalog) : Op ℕ → Bool
  | .price n => fee u n
  | _ => true

def priced (s : Catalog) (b : Box) (n : ℕ) :=
  V34Batch.same b n && fee s n

theorem step_good (s : Catalog) (b : Box) (op : Op ℕ) (h : good s op = true) :
    step (ordinary (priced s)) false b op = step (ordinary V34Batch.same) false b op := by
  cases op <;> simp_all [good, step, ordinary, angular, stepCore, priced]
  rfl

theorem run_good (slots : Catalog) :
    ∀ (ops : List (Op ℕ)) (s : Stack), ops.all (good slots) = true →
      run (ordinary (priced slots)) false ops s = run (ordinary V34Batch.same) false ops s
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | op :: ops, b :: s, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [run, step_good slots b op h.1, run_good slots ops _ h.2]


variable {u : Catalog} {Y : Config} {g : Grid}

theorem fee_sound (hs : u.table.Sound g) (hy : admissible Y)
    {n : ℕ} (hf : u.fee n = true) (hb : Contains g (chords Y) (V34Batch.box n)) :
    U < energy Y :=
  let hr : V34Batch.box (window n) = V34Batch.box n := Fast.current_eq n
  checked hs hy (hr.symm ▸ hb) (hints := hints n) (n := factors n)
    ((Fast.force (factors n) (Fast.rawCheck u.cols u.slots (window n) (hints n))).symm.trans hf)

theorem priced_sound (hs : u.table.Sound g) (hy : admissible Y) (hu : energy Y ≤ U)
    (b : Box) (n : ℕ) (h : u.priced b n = true) : ¬ Contains g (chords Y) b :=
  let eq : b = V34Batch.box n := funext (of_decide_eq_true ((Bool.and_eq_true ..).mp h).1)
  fun hb => (fee_sound hs hy ((Bool.and_eq_true ..).mp h).2 (eq ▸ hb)).not_ge hu

def accepted (u : Catalog) (ops : List (Op ℕ)) : Bool :=
  V34Batch.fast ops [V34Batch.initial] && ops.all u.good

theorem ordinary_bound (hs : u.table.Sound g) (hy : admissible Y)
    (hb : Contains g (chords Y) full) {ops : List (Op ℕ)} (h : u.accepted ops = true) :
    U < energy Y :=
  let ho := (Bool.and_eq_true ..).mp h
  let hm := V34Batch.fast_root ho.1
  let hx : (run (ordinary u.priced) false ops [full]).any List.isEmpty = true :=
    (run_good u ops [full] ho.2).symm ▸ hm
  lt_of_not_ge fun hu =>
    let hsafe := ordinary_sound (priced_sound hs hy hu)
    let ⟨t, he, hf⟩ := passing hx
    let ex : Excluded g (chords Y) t := by simp [Excluded, List.isEmpty_iff.mp hf]
    (excluded_cons.mp (run_sound hsafe ops [full] he ex)).1 hb

theorem grouped_bound (hs : u.table.Sound g) (hy : admissible Y)
    (hb : Contains g (chords Y) full) {trim angular : Box → Option Box}
    (ht : Retains g (chords Y) trim) (ha : Retains g (chords Y) angular)
    {angles : Bool} {p : Plan ℕ}
    (h : accepts ⟨trim, angular, u.priced⟩ angles p = true) : U < energy Y :=
  lt_of_not_ge fun hu => accepts_sound (c := ⟨trim, angular, u.priced⟩)
    (g := g) (x := chords Y) ⟨ht, ha, priced_sound hs hy hu⟩ h hb

end
end T17.Fast.Catalog

#print axioms T17.Fast.Catalog.ordinary_bound
#print axioms T17.Fast.Catalog.grouped_bound

