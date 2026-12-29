import OMAStatements.S_mo_139793

theorem OMA.solution : type_of% @OMA.S_mo_139793.main := by
  intro G _ σ hσ a u
  simp only [map_mul, map_inv, hσ]
  group
