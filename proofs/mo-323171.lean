import OMAStatements.S_mo_323171

theorem OMA.solution : type_of% @OMA.S_mo_323171.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d cX cY
    unfold OMA.S_mo_323171.virtualDim
    omega
  · intro actual d cX cY
    unfold OMA.S_mo_323171.excessDim OMA.S_mo_323171.virtualDim
    omega
  · intro actual d cX cY h
    unfold OMA.S_mo_323171.excessDim OMA.S_mo_323171.virtualDim
    omega
