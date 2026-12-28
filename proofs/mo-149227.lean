import OMAStatements.S_mo_149227

theorem OMA.solution : type_of% @OMA.S_mo_149227.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f x y
    unfold OMA.S_mo_149227.cr2
    rw [Int.add_comm x y]
    omega
  · intro f x
    unfold OMA.S_mo_149227.cr2
    rw [Int.add_zero]
    omega
  · intro f hadd x y
    unfold OMA.S_mo_149227.cr2
    have h0 := hadd 0 0
    rw [Int.add_zero] at h0
    rw [hadd x y]
    omega
