import OMAStatements.S_mo_138287

theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro a b u v w huv hvw
  cases u <;> cases v <;> cases w <;>
  simp only [OMA.S_mo_138287.weight, Bool.false_eq_true, ↓reduceIte]
  all_goals try (exfalso; exact huv rfl)
  all_goals try (exfalso; exact hvw rfl)
  · linarith [le_max_right (2 * a + b) (a + 2 * b)]
  · linarith [le_max_left (2 * a + b) (a + 2 * b)]
