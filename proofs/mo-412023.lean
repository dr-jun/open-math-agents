import OMAStatements.S_mo_412023

namespace OMA.P_mo_412023

private lemma proof : ∀ (G : Type*) [CommGroup G] (k : ℕ), 1 ≤ k → ∀ x : G,
    x ∈ derivedSeries G k ↔ x = 1 := by
  intro G _ k hk x
  have h1 : derivedSeries G 1 = ⊥ := by
    rw [derivedSeries_succ, derivedSeries_zero, eq_bot_iff]
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨a, _, b, _, rfl⟩
    simp [commutatorElement_def, mul_comm]
  have hle : derivedSeries G k ≤ ⊥ :=
    le_trans (derivedSeries_antitone G hk) (le_of_eq h1)
  constructor
  · intro hx; exact Subgroup.mem_bot.mp (hle hx)
  · rintro rfl; exact one_mem _

end OMA.P_mo_412023

theorem OMA.solution : type_of% @OMA.S_mo_412023.main :=
  OMA.P_mo_412023.proof
