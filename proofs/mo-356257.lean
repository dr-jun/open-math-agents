import OMAStatements.S_mo_356257

namespace OMA.P_mo_356257

private lemma proof (a b : ℝ) :
    Matrix.det !![(0 : ℝ), 0; a, b] = 0 ∧
    Matrix.det !![(0 : ℝ), a; b, 0] = -a * b ∧
    (Matrix.det !![(0 : ℝ), a; b, 0] ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0) := by
  have h1 : Matrix.det !![(0 : ℝ), 0; a, b] = 0 := by simp [Matrix.det_fin_two]
  have h2 : Matrix.det !![(0 : ℝ), a; b, 0] = -a * b := by simp [Matrix.det_fin_two]
  refine ⟨h1, h2, ?_⟩
  rw [h2, neg_mul, neg_ne_zero, mul_ne_zero_iff]

end OMA.P_mo_356257

theorem OMA.solution : type_of% @OMA.S_mo_356257.main :=
  OMA.P_mo_356257.proof
