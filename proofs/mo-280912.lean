import OMAStatements.S_mo_280912

namespace OMA.P_mo_280912

open OMA.S_mo_280912

private lemma proof : (∀ x y, 0 ≤ p x y ∧ 0 ≤ q x y) ∧
    (∑ x, ∑ y, p x y) = 1 ∧ (∑ x, ∑ y, q x y) = 1 ∧
    (∑ y, Real.sqrt (∑ x, pm x * (p x y / pm x - q x y / qm x) ^ 2)) = 0 ∧
    (∑ x, ∑ y, |p x y - q x y|) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y; fin_cases x <;> fin_cases y <;> simp [p, q] <;> norm_num
  · simp [Fin.sum_univ_two, p]; norm_num
  · simp [Fin.sum_univ_two, q]; norm_num
  · simp [Fin.sum_univ_two, p, q, pm, qm]; norm_num
  · simp [Fin.sum_univ_two, p, q]; norm_num

end OMA.P_mo_280912

theorem OMA.solution : type_of% @OMA.S_mo_280912.main :=
  OMA.P_mo_280912.proof
