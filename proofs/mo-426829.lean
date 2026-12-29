import OMAStatements.S_mo_426829

namespace OMA.P_mo_426829

private lemma adj_iff {A B : Type*} (f : A → B) :
    (∀ (S : Set A) (T : Set B), Set.image f S ⊆ T ↔ S ⊆ Set.preimage f T) ∧
    (∀ (T : Set B) (S : Set A), Set.preimage f T ⊆ S ↔ T ⊆ OMA.S_mo_426829.fStar f S) := by
  refine ⟨fun S T => Set.image_subset_iff, fun T S => ?_⟩
  constructor
  · intro h b hb a ha
    exact h (by simpa [Set.mem_preimage, ha] using hb)
  · intro h a ha
    exact h ha a rfl

end OMA.P_mo_426829

theorem OMA.solution : type_of% @OMA.S_mo_426829.main := by
  intro A B f
  exact OMA.P_mo_426829.adj_iff f
