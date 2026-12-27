import OMAStatements.S_mo_54173

theorem OMA.solution : type_of% @OMA.S_mo_54173.main := by
  intro M
  have h1 := M.face_tetra
  have h2 := M.euler_zero
  omega
