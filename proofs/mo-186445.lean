import OMAStatements.S_mo_186445

theorem OMA.solution : type_of% @OMA.S_mo_186445.main := by
  intro J hJ
  have hdiag : ∀ i : Fin 3, J i i < 0 := by
    intro i
    have hi := hJ (Pi.single i (1 : ℝ)) (by
      intro h0
      have := congr_fun h0 i
      simp at this)
    simp [Pi.single_apply] at hi
    linarith
  exact Finset.sum_neg (fun i _ => hdiag i) (Finset.univ_nonempty)
