import OMAStatements.S_mo_44918

theorem OMA.solution : type_of% @OMA.S_mo_44918.main :=
  fun C B _ _ _ _ _ _ _ _ _ _ _ _ a => (Algebra.norm_norm (R := C) (S := B) (a := a)).symm
