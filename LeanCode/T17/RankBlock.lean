import T17.RankCompactProof
import T17.ScreenKeys
import T17.MapCAP

/-! Graph coverage for all rank-screen blocks. -/

noncomputable section
namespace T17.Rank.Fast
open CAP.Enum T17.Screen5

def Pass (a : List (ℕ × ℕ)) (b : List ℕ) : Prop :=
  ∀ q ∈ keysOf a, ∀ Y, admissible Y → energy Y < U → Maps.Hist Y q → q ∈ b

def Discards (a : List ℕ) : Prop := ∀ q ∈ a, Record.Eliminated q

theorem Discards.append {a b : List ℕ} (h1 : Discards a) (h2 : Discards b) : Discards (a++b) :=
  fun q h => (List.mem_append.mp h).elim (h1 q) (h2 q)

theorem discard {r : List Packed} (h : allList Packed.check r = true) :
    Discards (r.map Packed.graph) :=
  fun q hq =>
    let ⟨w,hw,he⟩ := List.mem_map.mp hq
    he ▸ Packed.eliminated ((allList_iff _ _).mp h w hw)

def spans (a : ℕ × ℕ) (b c : List ℕ) : Bool :=
  allList (fun q => b.contains q || c.contains q) (blockKeys a)

theorem block {a : ℕ × ℕ} {b c : List ℕ} (hs : spans a b c = true) (hc : Discards c) :
    Pass [a] b :=
  fun q h Y hy hu hh =>
    have h1 : q ∈ blockKeys a := by simpa [keysOf] using h
    let h2 := Bool.or_eq_true_iff.mp ((allList_iff _ _).mp hs q h1)
    h2.elim (fun e => by simpa using e) (fun e =>
        False.elim (lt_asymm hu (hc q (by simpa using e) Y hy hh.1 hh.2.1)))

theorem Pass.append {a b : List (ℕ × ℕ)} {c d : List ℕ} (h : Pass a c) (g : Pass b d) :
    Pass (a++b) (c++d) :=
  fun q hq Y hy hu hh => List.mem_append.mpr
    ((List.mem_append.mp ((keys_append a b) ▸ hq)).imp
      (fun w => h q w Y hy hu hh) (fun w => g q w Y hy hu hh))

theorem Pass.congr {a b : List (ℕ × ℕ)} {c d : List ℕ}
    (h : Pass a c) (e : a = b) (f : c = d) : Pass b d := e ▸ f ▸ h

end T17.Rank.Fast

