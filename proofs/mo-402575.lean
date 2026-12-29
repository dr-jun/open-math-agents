import OMAStatements.S_mo_402575

namespace OMA.P_mo_402575

open Matrix

private lemma proof (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![1, r; r, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![1 / (1 - r ^ 2), -r / (1 - r ^ 2); -r / (1 - r ^ 2), 1 / (1 - r ^ 2)]
    K * J = 1 ∧ (∑ i, ∑ j, J i j) = 2 / (1 + r) ∧ (∑ i, ∑ j, J i j) ≤ 2 := by
  dsimp only
  have hden : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hp1 : 0 < 1 + r := by linarith
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      field_simp [hden] <;> ring
  · simp [Fin.sum_univ_two]
    field_simp [hden, ne_of_gt hp1]
    ring
  · simp [Fin.sum_univ_two]
    have hsum : (1 - r ^ 2)⁻¹ + -r / (1 - r ^ 2) + (-r / (1 - r ^ 2) + (1 - r ^ 2)⁻¹) =
        2 / (1 + r) := by
      field_simp [hden, ne_of_gt hp1]; ring
    rw [hsum, div_le_iff₀ hp1]
    linarith

end OMA.P_mo_402575

theorem OMA.solution : type_of% @OMA.S_mo_402575.main :=
  OMA.P_mo_402575.proof
