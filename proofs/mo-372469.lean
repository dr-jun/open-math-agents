import OMAStatements.S_mo_372469

namespace OMA.P_mo_372469

open scoped InnerProductSpace

private lemma proof {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (hv : v ≠ 0) :
    Real.arccos (⟪v, v⟫_ℝ / (‖v‖ * ‖v‖)) = 0 ∧
    Real.arccos (⟪v, -v⟫_ℝ / (‖v‖ * ‖-v‖)) = Real.pi := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h1 : ⟪v, v⟫_ℝ / (‖v‖ * ‖v‖) = 1 := by
    rw [real_inner_self_eq_norm_sq, sq]
    exact div_self (mul_ne_zero hn hn)
  have h2 : ⟪v, -v⟫_ℝ / (‖v‖ * ‖-v‖) = -1 := by
    rw [inner_neg_right, norm_neg, real_inner_self_eq_norm_sq, sq, neg_div]
    rw [div_self (mul_ne_zero hn hn)]
  rw [h1, h2, Real.arccos_one, Real.arccos_neg_one]
  exact ⟨rfl, rfl⟩

end OMA.P_mo_372469

theorem OMA.solution : type_of% @OMA.S_mo_372469.main :=
  @OMA.P_mo_372469.proof
