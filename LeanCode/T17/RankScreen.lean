import T17.RankHulls
import T17.RankHistogram
import T17.RankExample

/-!
# Rank elimination by certified shared curves

The only graph-specific data are the integer matrices, shift and row
bounds. Each of the 136 curve minima is calculated and proved by the
logarithmic-time query, with no supplied minimum value.
-/

noncomputable section
namespace T17.Rank
open CAP.Enum

structure Record where
  graph : ℕ
  B : ℕ
  Z : ℕ
  shift : ℤ
  h : ℤ
  z : ℕ
  threshold : ℤ

namespace Record

def witness (r : Record) : Witness where
  B := unpackTable r.B 32
  Z := unpackTable r.Z 32
  shift := r.shift
  h := r.h
  z := fun i => unpack r.z 64 i.val
  threshold := r.threshold
  base := 107881513663
  values := fun i j =>
    (Curve.tree (pairType r.graph i j)).query (unpackTable r.Z 32 i j)

def check (r : Record) : Bool := r.witness.check

theorem supports_valid (r : Record) {Y : Config} (h : Shares.legal Y (pairType r.graph)) :
    supports Y r.witness.realZ (fun i j => h3.price (pairType r.graph i j) (G Y i j))
      r.witness.support := fun i j hij =>
  let ⟨hv,hh,hd⟩ := h i j hij
  Curve.query_sound (unpackTable r.Z 32 i j) hv hh hd

def Eliminated (g : ℕ) : Prop :=
  ∀ Y : Config, admissible Y → Shares.legal Y (pairType g) →
    h3.histogram Y (pairType g) → U < energy Y

theorem base_bound :
    supportUnit * 107881513663 ≤ 100 * (((h3.base : ℝ) + 136 * Shares.loss) / 2^49) := by
  norm_num [supportUnit, h3, Shares.loss]

theorem eliminated {r : Record} (hc : r.check = true) : Eliminated r.graph := by
  intro Y ha hd hh
  apply r.witness.exclusion (Witness.check_sound hc) ha _ (r.supports_valid hd)
  rw [show r.witness.base = 107881513663 from rfl, Int.cast_ofNat]
  unfold Shares.histogram at hh
  linarith only [hh, base_bound]

theorem discard {rs : List Record} (hc : allList check rs = true)
    {g : ℕ} (hg : g ∈ rs.map graph) : Eliminated g :=
  let ⟨r,hr,e⟩ := List.mem_map.mp hg
  e ▸ eliminated ((allList_iff _ _).mp hc r hr)

end Record
end T17.Rank

