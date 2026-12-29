import OMAStatements.S_mo_85443

namespace OMA.P_mo_85443

private lemma proof (c : Fin 4 → ZMod 2) :
    (∀ i j : Fin 4, i ≠ j → (∑ f : Fin 4, if f ≠ i ∧ f ≠ j then c f else 0) = 0) ↔
      (∀ f : Fin 4, c f = c 0) := by
  constructor
  · intro h f
    fin_cases f
    · rfl
    · have h0 := h 2 3 (by decide)
      simp [Fin.sum_univ_four] at h0
      have := congr_arg (· + c 1) h0
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
    · have h0 := h 1 3 (by decide)
      simp [Fin.sum_univ_four] at h0
      have := congr_arg (· + c 2) h0
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
    · have h0 := h 1 2 (by decide)
      simp [Fin.sum_univ_four] at h0
      have := congr_arg (· + c 3) h0
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
  · intro h i j hij
    simp_rw [h]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_four, CharTwo.add_self_eq_zero]

end OMA.P_mo_85443

theorem OMA.solution : type_of% @OMA.S_mo_85443.main :=
  OMA.P_mo_85443.proof
