import OMAStatements.S_mo_250892

namespace OMA.P_mo_250892

private lemma proof :
    OMA.S_mo_250892.Q * OMA.S_mo_250892.Q.transpose = 1 ∧
    OMA.S_mo_250892.Q * OMA.S_mo_250892.A * OMA.S_mo_250892.Q.transpose = OMA.S_mo_250892.A ∧
    OMA.S_mo_250892.Q.trace = 0 ∧
    OMA.S_mo_250892.A + OMA.S_mo_250892.A = OMA.S_mo_250892.D ∧
    (4 + 4 + 1 + 1 : ℝ) < 8 + 6 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_250892.Q, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_250892.Q, OMA.S_mo_250892.A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  · simp [OMA.S_mo_250892.Q, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [OMA.S_mo_250892.A, OMA.S_mo_250892.D, Matrix.add_apply]

end OMA.P_mo_250892

theorem OMA.solution : type_of% @OMA.S_mo_250892.main :=
  OMA.P_mo_250892.proof
