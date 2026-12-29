import OMAStatements.S_mse_2069657

namespace OMA.P_mse_2069657

private lemma proof :
    (∀ a j : ℝ, a * (1 - a) ≠ 0 → 1 / (a * (1 - a)) = j / 432 →
      (1 - 2 * a) ^ 2 = (j - 1728) / j) ∧
    (∀ k : ℝ, k < -864 → 0 < OMA.S_mse_2069657.d k ∧
      (OMA.S_mse_2069657.d k) ^ 2 + (k / 432) * OMA.S_mse_2069657.d k + 1 = 0 ∧
      OMA.S_mse_2069657.d k + (OMA.S_mse_2069657.d k)⁻¹ = -k / 432) := by
  constructor
  · intro a j hne hj
    have hj0 : j ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hj
      exact div_ne_zero one_ne_zero hne hj
    have hmul : j * (a * (1 - a)) = 432 := by
      rw [div_eq_iff hne] at hj; linarith
    field_simp [hj0]
    nlinarith
  · intro k hk
    have hdisc : 0 ≤ 4 * k ^ 2 - 1728 ^ 2 := by nlinarith
    have hsq : Real.sqrt (4 * k ^ 2 - 1728 ^ 2) ^ 2 = 4 * k ^ 2 - 1728 ^ 2 :=
      Real.sq_sqrt hdisc
    have hpos_d : 0 < OMA.S_mse_2069657.d k := by
      unfold OMA.S_mse_2069657.d
      have hs : Real.sqrt (4 * k ^ 2 - 1728 ^ 2) < -2 * k := by
        nlinarith [Real.sqrt_nonneg (4 * k ^ 2 - 1728 ^ 2)]
      exact div_pos (by linarith) (by norm_num)
    have hquad : (OMA.S_mse_2069657.d k) ^ 2 + (k / 432) * OMA.S_mse_2069657.d k + 1 = 0 := by
      unfold OMA.S_mse_2069657.d
      ring_nf; rw [show (-2985984 + k ^ 2 * 4) = 4 * k ^ 2 - 1728 ^ 2 by ring, hsq]; ring
    have hinv : OMA.S_mse_2069657.d k + (OMA.S_mse_2069657.d k)⁻¹ = -k / 432 := by
      have hd0 : OMA.S_mse_2069657.d k ≠ 0 := ne_of_gt hpos_d
      field_simp [hd0]
      linarith
    exact ⟨hpos_d, hquad, hinv⟩

end OMA.P_mse_2069657

theorem OMA.solution : type_of% @OMA.S_mse_2069657.main :=
  OMA.P_mse_2069657.proof
