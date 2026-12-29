import OMAStatements.S_mo_322598

namespace OMA.P_mo_322598

private lemma proof (P : Type) [Fintype P] [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] :
    ∃ f : P → Finset P, ∀ x y, f x ⊆ f y ↔ x ≤ y := by
  refine ⟨fun x => Finset.univ.filter (fun z => z ≤ x), fun x y => ?_⟩
  constructor
  · intro h
    have hx : x ∈ Finset.univ.filter (fun z => z ≤ x) := by simp
    exact (Finset.mem_filter.mp (h hx)).2
  · intro hxy z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.trans hxy⟩

end OMA.P_mo_322598

theorem OMA.solution : type_of% @OMA.S_mo_322598.main :=
  fun P _ _ _ => OMA.P_mo_322598.proof P
