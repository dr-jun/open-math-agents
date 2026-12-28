import OMAStatements.S_mo_501831

theorem OMA.solution : type_of% @OMA.S_mo_501831.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨a, b⟩ ⟨c, d⟩
    simp [OMA.S_mo_501831.FilteredPhi1.tensor, Int.add_comm]
  · intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    simp [OMA.S_mo_501831.FilteredPhi1.tensor, Int.add_assoc]
  · intro ⟨a, b⟩
    simp [OMA.S_mo_501831.FilteredPhi1.tensor, OMA.S_mo_501831.FilteredPhi1.unit]
  · intro ⟨a, b⟩
    simp only [OMA.S_mo_501831.FilteredPhi1.tensor, OMA.S_mo_501831.FilteredPhi1.dual,
      OMA.S_mo_501831.FilteredPhi1.unit, Int.add_right_neg]
  · rfl
  · intro M N hM hN
    unfold OMA.S_mo_501831.IsWeaklyAdmissible OMA.S_mo_501831.FilteredPhi1.tensor at *
    rw [hM, hN]
  · intro M hM
    unfold OMA.S_mo_501831.IsWeaklyAdmissible OMA.S_mo_501831.FilteredPhi1.dual at *
    rw [hM]
  · intro ⟨a, b⟩ ⟨c, d⟩
    simp only [OMA.S_mo_501831.defect, OMA.S_mo_501831.FilteredPhi1.tensor]
    omega
  · intro M
    unfold OMA.S_mo_501831.IsWeaklyAdmissible OMA.S_mo_501831.defect
    omega
