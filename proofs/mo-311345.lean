import OMAStatements.S_mo_311345

namespace OMA.P_mo_311345

open OMA.S_mo_311345 Polynomial

private lemma proof :
    P 0 = 1 ∧ P 1 = X ∧ P 2 = X ^ 2 + 2 ∧ P 3 = X ^ 3 + 3 * X ∧
    P 4 = X ^ 4 + 4 * X ^ 2 + 6 ∧ P 5 = X ^ 5 + 5 * X ^ 3 + 10 * X ∧
    P 6 = X ^ 6 + 6 * X ^ 4 + 15 * X ^ 2 + 20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [P, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.choose]

end OMA.P_mo_311345

theorem OMA.solution : type_of% @OMA.S_mo_311345.main :=
  OMA.P_mo_311345.proof
