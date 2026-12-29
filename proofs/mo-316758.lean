import OMAStatements.S_mo_316758

namespace OMA.P_mo_316758

private lemma proof (n : ℕ) (A B : Polynomial ℝ) (hAdeg : A.natDegree ≤ n) (hBdeg : B.natDegree ≤ n)
    (hA : ∀ i, 0 ≤ A.coeff i) (hB : ∀ i, 0 ≤ B.coeff i) (i : ℕ) :
    0 ≤ (A * B).coeff i ∧
    (0 < (A * B).coeff i ↔ ∃ j k, j + k = i ∧ 0 < A.coeff j ∧ 0 < B.coeff k) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => A.coeff j * B.coeff k)]
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hA j) (hB (i - j)), ?_⟩
  rw [Finset.sum_pos_iff_of_nonneg (fun j _ => mul_nonneg (hA j) (hB (i - j)))]
  constructor
  · rintro ⟨j, hj_mem, hpos⟩
    have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    refine ⟨j, i - j, Nat.add_sub_cancel' hj_le, ?_, ?_⟩
    · by_contra hle; have : A.coeff j = 0 := le_antisymm (not_lt.mp hle) (hA j); simp [this] at hpos
    · by_contra hle; have : B.coeff (i - j) = 0 := le_antisymm (not_lt.mp hle) (hB (i - j)); simp [this] at hpos
  · rintro ⟨j, k, hjk, hj, hk⟩
    have hki : i - j = k := by omega
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    rw [hki]
    exact mul_pos hj hk

end OMA.P_mo_316758

theorem OMA.solution : type_of% @OMA.S_mo_316758.main :=
  OMA.P_mo_316758.proof
