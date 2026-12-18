import T17.Screen6PosPrice

/-! C10. Keep four checked price slices in a single input block. This
form avoids expanding the complete price records during simplification. -/
namespace T17.Screen6.Fuse
open Screen5
theorem all {L : List Instance} (h : L.all Pos.check = true) : L.all Instance.check = true :=
  Pos.all h

theorem pair {L R : List Instance} (hl : L.all Instance.check = true)
    (hr : R.all Instance.check = true) : (L ++ R).all Instance.check = true :=
  (List.all_append ..).trans (Bool.and_eq_true_iff.mpr ⟨hl,hr⟩)

theorem block {L R S T : List Instance} (hl : L.all Instance.check = true)
    (hr : R.all Instance.check = true) (hs : S.all Instance.check = true)
    (ht : T.all Instance.check = true) :
    (L ++ R ++ S ++ T).all Instance.check = true :=
  pair (pair (pair hl hr) hs) ht

end T17.Screen6.Fuse
#print axioms T17.Screen6.Fuse.block
