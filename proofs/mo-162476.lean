import OMAStatements.S_mo_162476

namespace OMA.P_mo_162476

open OMA.S_mo_162476

private lemma proof :
    Function.Injective lineSum ∧ Finset.univ.image lineSum = Finset.Icc (0 : ℤ) 11 := by
  constructor
  · intro x y hxy
    rcases x with ⟨d1, u1, v1⟩
    rcases y with ⟨d2, u2, v2⟩
    fin_cases d1 <;> fin_cases u1 <;> fin_cases v1 <;>
    fin_cases d2 <;> fin_cases u2 <;> fin_cases v2 <;>
    simp [lineSum, cube, Fin.sum_univ_two] at hxy ⊢
  · decide

end OMA.P_mo_162476

theorem OMA.solution : type_of% @OMA.S_mo_162476.main :=
  OMA.P_mo_162476.proof
