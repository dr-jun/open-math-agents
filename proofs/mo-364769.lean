import OMAStatements.S_mo_364769

namespace OMA.P_mo_364769

private lemma proof :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 2]
    let P : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, 1]
    P * Q = 1 ∧ Q * P = 1 ∧ Q * B * P = !![-1, -1; 4, 3] ∧
      Q * B * P ≠ !![1, 0; 1, 1] := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end OMA.P_mo_364769

theorem OMA.solution : type_of% @OMA.S_mo_364769.main :=
  OMA.P_mo_364769.proof
