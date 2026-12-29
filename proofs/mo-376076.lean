import OMAStatements.S_mo_376076

namespace OMA.P_mo_376076

private lemma proof : ∀ c : ℝ, 0 < c → ∃ l : ℝ, l < 0 ∧ ∃ u du : ℝ → ℝ,
    u 0 = 1 ∧ (∀ x, HasDerivAt u (du x) x ∧ HasDerivAt du (-l * u x - c * u x) x) ∧
    u 0 = u (2 * Real.pi) ∧ du 0 = du (2 * Real.pi) := by
  intro c hc
  refine ⟨-c, by linarith, fun _ => 1, fun _ => 0, rfl, fun x => ⟨hasDerivAt_const x 1, ?_⟩, rfl, rfl⟩
  have hz : -(-c) * (1 : ℝ) - c * 1 = 0 := by ring
  rw [hz]
  exact hasDerivAt_const x 0

end OMA.P_mo_376076

theorem OMA.solution : type_of% @OMA.S_mo_376076.main :=
  OMA.P_mo_376076.proof
