import OMAStatements.S_mo_94143

namespace OMA.P_mo_94143

private lemma prod_eq (k : ℕ) :
    ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) =
      ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    simp only [pow_one, sub_sub_cancel, ← pow_add]
    congr 1
    have h : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    omega

private lemma proof :
    (∀ k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) =
      ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) ∧
    Summable (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) := by
  refine ⟨prod_eq, ?_⟩
  simp_rw [prod_eq]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) ?_
  have : 2 * k ≤ k * (k + 1) := by cases k with | zero => norm_num | succ m => nlinarith
  omega

end OMA.P_mo_94143

theorem OMA.solution : type_of% @OMA.S_mo_94143.main :=
  OMA.P_mo_94143.proof
