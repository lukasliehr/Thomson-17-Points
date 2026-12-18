import T17.Screen6Data
import T17.Screen6Domain

/-! C10. All 43 tag-six graph keys have degree-five certificates on
the weaker domain. The stronger domain and analytic hypotheses also suffice. -/
namespace T17.Screen6
open Screen5

variable {q : ℕ} {Y : Config}

theorem exclude_weak (hq : q ∈ Keys rows) (ha : admissible Y)
    (hd : InDomain false q Y) : U < energy Y :=
  let ⟨a,he,eq⟩ := List.mem_map.mp hq
  have es : a.strong = false := Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp weak a he)
  have hdom : InDomain a.strong a.graph Y := es.symm ▸ (eq.symm ▸ hd : InDomain false a.graph Y)
  Instance.valid (List.all_eq_true.mp accepted a he) ha hdom

theorem exclude (hq : q ∈ Keys rows) (ha : admissible Y)
    (hd : InDomain true q Y) : U < energy Y :=
  exclude_weak hq ha (weaken hd)

theorem no_key (h : Hypotheses Y q) : q ∉ Keys rows :=
  fun hq => (exclude_weak hq h.adm (h.domain false)).not_ge h.energy_bound

end T17.Screen6
#print axioms T17.Screen6.exclude_weak
#print axioms T17.Screen6.exclude
#print axioms T17.Screen6.no_key
