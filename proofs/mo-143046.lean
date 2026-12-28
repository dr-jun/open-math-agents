import OMAStatements.S_mo_143046

theorem OMA.solution : type_of% @OMA.S_mo_143046.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V E F g ht he
    unfold OMA.S_mo_143046.IsTriangulated at ht
    unfold OMA.S_mo_143046.eulerChar at he
    omega
  · intro V E F ht he
    unfold OMA.S_mo_143046.IsTriangulated at ht
    unfold OMA.S_mo_143046.eulerChar at he
    omega
  · exact ⟨by unfold OMA.S_mo_143046.IsTriangulated; omega, by unfold OMA.S_mo_143046.eulerChar; omega⟩
