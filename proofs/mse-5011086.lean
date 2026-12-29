import OMAStatements.S_mse_5011086

namespace OMA.P_mse_5011086

private lemma proof (n : ℕ) (hn : 1 < n) :
    ((∃ k : ℕ, 3 * n + 1 = 2 ^ k) ↔ (∃ j : ℕ, 1 < j ∧ n = (4 ^ j - 1) / 3)) := by
  constructor
  · rintro ⟨k, hk⟩
    have hmod : 2 ^ k % 3 = 1 := by omega
    have hev : k % 2 = 0 := by
      by_contra hodd
      have h2 : k % 2 = 1 := by omega
      have : 2 ^ k % 3 = 2 := by
        rw [show k = 2 * (k / 2) + 1 by omega, pow_add, pow_mul]
        have h4 : (2 ^ 2) ^ (k / 2) % 3 = 1 := by
          rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.pow_mod]; simp
        rw [Nat.mul_mod, h4]; norm_num
      omega
    refine ⟨k / 2, ?_, ?_⟩
    · by_contra hle
      have hk_le : k ≤ 2 := by omega
      interval_cases k <;> omega
    · have h4 : 4 ^ (k / 2) = 2 ^ k := by
        rw [show k = 2 * (k / 2) by omega, pow_mul]; norm_num
      omega
  · rintro ⟨j, hj, rfl⟩
    refine ⟨2 * j, ?_⟩
    have h4 : 2 ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
    have hdvd : 3 ∣ 4 ^ j - 1 := by
      have : (4 : ℕ) ^ j % 3 = 1 := by rw [Nat.pow_mod]; simp
      omega
    rw [h4]
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by norm_num)
    omega

end OMA.P_mse_5011086

theorem OMA.solution : type_of% @OMA.S_mse_5011086.main :=
  OMA.P_mse_5011086.proof
