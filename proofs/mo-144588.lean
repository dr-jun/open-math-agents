import OMAStatements.S_mo_144588

theorem OMA.solution : type_of% @OMA.S_mo_144588.main := by
  intro R D
  refine ⟨?_, ?_, ?_⟩
  · have h1 := R.rr D
    have h2 := R.l_nonneg (R.dual D)
    omega
  · intro hd
    have h1 := R.rr D
    omega
  · have h1 := R.deg_dual D
    omega
