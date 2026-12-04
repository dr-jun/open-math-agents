import OMAStatements.S_mo_27451

/-! Positive peptide totals allow cross-multiplication. Even strictly positive
protein abundances can give identical pooled ratios and different component ratios.
The statement is due to @jaredwilder in PR #111401. Proof by @dr-jun. -/
open OMA.S_mo_27451

theorem OMA.solution : type_of% @OMA.S_mo_27451.main := by
  constructor
  · intro n m P r x y _
    constructor
    · intro h i
      obtain ⟨hp, hr⟩ := h i
      exact ⟨hp, sub_eq_zero.mpr ((div_eq_iff hp.ne').mp hr)⟩
    · intro h i
      obtain ⟨hp, hr⟩ := h i
      exact ⟨hp, (div_eq_iff hp.ne').mpr (sub_eq_zero.mp hr)⟩
  · let half : Fin 2 → ℝ := fun _ => 1 / 2
    let shifted : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    refine ⟨2, 1, fun _ => Finset.univ, fun _ => 1, half, half, shifted, half, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      norm_num [half]
    · intro p
      fin_cases p <;> norm_num [half, shifted, Matrix.cons_val_zero, Matrix.cons_val_one]
    · intro i
      norm_num [half, Fin.sum_univ_two]
    · intro i
      norm_num [half, shifted, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    all_goals norm_num [half, shifted, Matrix.cons_val_zero]
