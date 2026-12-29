import OMAStatements.S_mse_3089560

namespace OMA.P_mse_3089560

private lemma proof (n : ℕ) :
    (∀ i ≤ n, OMA.S_mse_3089560.label n i ≤ n) ∧
    (∀ i j, i ≤ n → j ≤ n → OMA.S_mse_3089560.label n i = OMA.S_mse_3089560.label n j → i = j) ∧
    (∀ v ≤ n, ∃ i ≤ n, OMA.S_mse_3089560.label n i = v) ∧
    (∀ i < n, ((OMA.S_mse_3089560.label n (i + 1) : ℤ) - OMA.S_mse_3089560.label n i).natAbs = n - i) := by
  unfold OMA.S_mse_3089560.label
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi; split_ifs <;> omega
  · intro i j hi hj h; split_ifs at h <;> omega
  · intro v hv
    by_cases h : 2 * v ≤ n
    · exact ⟨2 * v, h, by split_ifs <;> omega⟩
    · exact ⟨2 * (n - v) + 1, by omega, by split_ifs <;> omega⟩
  · intro i hi; split_ifs <;> omega

end OMA.P_mse_3089560

theorem OMA.solution : type_of% @OMA.S_mse_3089560.main :=
  OMA.P_mse_3089560.proof
