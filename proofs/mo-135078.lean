import OMAStatements.S_mo_135078

theorem OMA.solution : type_of% @OMA.S_mo_135078.main := by
  constructor
  · intro a ha T
    simpa [mul_zero, Complex.exp_zero] using integral_exp_mul_complex ha (a := (0 : ℝ)) (b := T)
  · intro T
    simp
