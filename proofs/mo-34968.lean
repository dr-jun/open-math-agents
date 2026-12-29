import OMAStatements.S_mo_34968

namespace OMA.P_mo_34968

private lemma proof :
    (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E),
      (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 ≤ 1 → ‖x - y‖ ≤ 2) ∧
    (∃ x y : ℝ, (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 ≤ 1 ∧ ‖x - y‖ = 2) := by
  constructor
  · intro E _ _ x y h
    have hpar := parallelogram_law_with_norm ℝ x y
    have hsq : ‖x - y‖ ^ 2 ≤ 4 := by
      have h1 : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
        simpa [sq] using hpar
      nlinarith [sq_nonneg ‖x + y‖]
    nlinarith [norm_nonneg (x - y)]
  · exact ⟨1, -1, by norm_num, by norm_num⟩

end OMA.P_mo_34968

theorem OMA.solution : type_of% @OMA.S_mo_34968.main :=
  OMA.P_mo_34968.proof
