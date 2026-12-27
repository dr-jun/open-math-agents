import OMAStatements.S_mo_424661

theorem OMA.solution : type_of% @OMA.S_mo_424661.main := by
  intro x hx
  have h1 := x.ab_formula
  unfold OMA.S_mo_424661.isPerfect at hx
  omega
