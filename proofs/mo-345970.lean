import OMAStatements.S_mo_345970

namespace OMA.P_mo_345970

open OMA.S_mo_345970

private lemma proof :
    (∀ k : ℕ,
      (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
        if i + j = k then bernoulliHalf i * bernoulliHalf j else 0)
        = binomPMF 2 (1 / 2) k) ∧
    (∀ k : ℕ,
      (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
        if i * j = k then bernoulliHalf i * bernoulliHalf j else 0)
        = binomPMF 1 (1 / 4) k) ∧
    (∑' k : ℕ, bernoulliHalf k = 1) ∧
    (∀ k : ℕ, 0 ≤ bernoulliHalf k) ∧
    (bernoulliHalf 0 = 1 / 2 ∧ bernoulliHalf 1 = 1 / 2) ∧
    (binomPMF 1 (1 / 2) = bernoulliHalf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    match k with
    | 0 => norm_num [bernoulliHalf, binomPMF]
    | 1 => norm_num [bernoulliHalf, binomPMF]
    | 2 => norm_num [bernoulliHalf, binomPMF]
    | k + 3 => simp [bernoulliHalf, binomPMF]
  · intro k
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    match k with
    | 0 => norm_num [bernoulliHalf, binomPMF]
    | 1 => norm_num [bernoulliHalf, binomPMF]
    | k + 2 => simp [bernoulliHalf, binomPMF]
  · rw [tsum_eq_sum (s := Finset.range 2)]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [bernoulliHalf]
    · intro k hk
      rw [Finset.mem_range] at hk
      simp [bernoulliHalf, show k ≠ 0 by omega, show k ≠ 1 by omega]
  · intro k
    unfold bernoulliHalf
    split_ifs <;> norm_num
  · norm_num [bernoulliHalf]
  · funext k
    match k with
    | 0 => norm_num [bernoulliHalf, binomPMF]
    | 1 => norm_num [bernoulliHalf, binomPMF]
    | k + 2 => simp [bernoulliHalf, binomPMF]

end OMA.P_mo_345970

theorem OMA.solution : type_of% @OMA.S_mo_345970.main :=
  OMA.P_mo_345970.proof
