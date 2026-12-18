import T17.MapZeroKeys
import T17.ScreenKeys1
import T17.ScreenKeys2
import T17.ScreenKeys3
import T17.ScreenKeys4
import T17.ScreenKeys5
import T17.ScreenKeys6

/-! The source archive, rank survivors and box survivors use one common
    graph6 representation in all seven deficits. -/
noncomputable section
namespace T17.Maps
open T17.Screen5

def allFront : List Graph :=
  keysOf Keys0.before ++
  keysOf Keys1.before ++
  keysOf Keys2.before ++
  keysOf Keys3.before ++
  keysOf Keys4.before ++
  keysOf Keys5.before ++
  keysOf Keys6.before

theorem allFront_length : allFront.length = 2399639 := by
  simp only [allFront,List.length_append,keys_length,
    Keys0.before_size, Keys1.before_size, Keys2.before_size, Keys3.before_size, Keys4.before_size, Keys5.before_size, Keys6.before_size]

def allKept : List Graph :=
  keysOf Keys0.after ++
  keysOf Keys1.after ++
  keysOf Keys2.after ++
  keysOf Keys3.after ++
  keysOf Keys4.after ++
  keysOf Keys5.after ++
  keysOf Keys6.after

theorem allKept_length : allKept.length = 361472 := by
  simp only [allKept,List.length_append,keys_length,
    Keys0.after_size, Keys1.after_size, Keys2.after_size, Keys3.after_size, Keys4.after_size, Keys5.after_size, Keys6.after_size]

def allTop : List Graph :=
  keysOf Keys0.finalRows ++
  keysOf Keys1.finalRows ++
  keysOf Keys2.finalRows ++
  keysOf Keys3.finalRows ++
  keysOf Keys4.finalRows ++
  keysOf Keys5.finalRows ++
  keysOf Keys6.finalRows

theorem allTop_length : allTop.length = 2238 := by
  simp only [allTop,List.length_append,keys_length,
    Keys0.finalRows_size, Keys1.finalRows_size, Keys2.finalRows_size, Keys3.finalRows_size, Keys4.finalRows_size, Keys5.finalRows_size, Keys6.finalRows_size]

theorem front0_subset : front0 ⊆ allFront := by
  rw [front0_eq]
  exact fun _ x => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (x))))))))))))

theorem Arrives.enlarge {Y : Config} {a b : List Graph} (h : Arrives Y a) (sub : a ⊆ b) :
    Arrives Y b := let ⟨g,t,hg⟩ := h; ⟨g,sub t,hg⟩

theorem Survives.restrict {Y : Config} {a b : List Graph} (h : Survives Y b) (sub : a ⊆ b) :
    Survives Y a := fun g hg => h g (sub hg)

theorem Survives.append {Y : Config} {a b : List Graph}
    (ha : Survives Y a) (hb : Survives Y b) : Survives Y (a++b) :=
  fun g hg => (List.mem_append.mp hg).elim (ha g) (hb g)

theorem allFront_survives {Y : Config}
    (h0 : Survives Y (keysOf Keys0.before))
    (h1 : Survives Y (keysOf Keys1.before))
    (h2 : Survives Y (keysOf Keys2.before))
    (h3 : Survives Y (keysOf Keys3.before))
    (h4 : Survives Y (keysOf Keys4.before))
    (h5 : Survives Y (keysOf Keys5.before))
    (h6 : Survives Y (keysOf Keys6.before)) :
    Survives Y allFront :=
  ((((((h0).append h1).append h2).append h3).append h4).append h5).append h6

end T17.Maps
#print axioms T17.Maps.allFront_length
#print axioms T17.Maps.allTop_length

