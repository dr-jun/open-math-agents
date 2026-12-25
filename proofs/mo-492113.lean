import OMAStatements.S_mo_492113

theorem OMA.solution : type_of% @OMA.S_mo_492113.main := by
  intro K _ _ a b
  refine ⟨{a, b}, ?_, ?_⟩
  · intro x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hfac : x ^ 2 - (a + b) * x + a * b = (x - a) * (x - b) := by ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · by_cases h : a = b
    · subst h; simp
    · simp [h]
