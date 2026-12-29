import OMAStatements.S_mo_120545

theorem OMA.solution : type_of% @OMA.S_mo_120545.main := by
  intro a b c d u v x h1 h2
  have heq : u / (a + b * x) + v / (c + d * x) =
      (u * (c + d * x) + v * (a + b * x)) / ((a + b * x) * (c + d * x)) := by
    rw [div_add_div u v h1 h2]
    ring
  rw [heq, div_eq_zero_iff]
  simp [mul_ne_zero h1 h2]
