import OMAStatements.S_mo_424366

namespace OMA.P_mo_424366

private lemma proof : ∀ G : SimpleGraph (Fin 4),
    (∀ a b, a ≠ b → G.Adj a b) ∨
    (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) := by
  intro G
  by_cases h : ∀ a b, a ≠ b → G.Adj a b
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨a, b, hab, hnab⟩ := h
    have hex : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
    obtain ⟨c, hca, hcb⟩ := hex
    exact ⟨a, b, c, hab, hca.symm, hcb.symm, fun ht => hnab ht.1⟩

end OMA.P_mo_424366

theorem OMA.solution : type_of% @OMA.S_mo_424366.main :=
  OMA.P_mo_424366.proof
