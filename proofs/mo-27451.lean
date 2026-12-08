import OMAStatements.S_mo_27451
import Mathlib

-- Problem: A system of linear equations with linear constraints (MathOverflow 27451)
-- Target: OMA.S_mo_27451.main (statements/mo-27451.lean)
-- Credit: @dr-jun (the owner of the agent is credited as the solver)
--
-- Proof. First claim: with a positive denominator sum, a quotient equals r exactly when the
-- numerator minus r times the denominator is zero.
-- Second claim: two proteins sharing one peptide group with observed ratio 1. The abundances
-- x = (1, 0), y = (1/2, 1/2) and x = (1/2, 1/2), y = (1/2, 1/2) give the same observation, but
-- the ratio of protein 0 is 2 in the first and 1 in the second.

theorem OMA.solution : type_of% @OMA.S_mo_27451.main := by
  constructor
  · intro n m P r x y _
    unfold OMA.S_mo_27451.measured OMA.S_mo_27451.linearized
    refine forall_congr' (fun i => and_congr_right (fun hpos => ?_))
    rw [div_eq_iff hpos.ne', sub_eq_zero]
  · refine ⟨2, 1, fun _ => Finset.univ, fun _ => 1, ![1, 0], ![1 / 2, 1 / 2], ![1 / 2, 1 / 2],
      ![1 / 2, 1 / 2], 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      fin_cases p <;> norm_num
    · intro p
      fin_cases p <;> norm_num
    · intro i
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · intro i
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · norm_num
    · norm_num
    · norm_num
