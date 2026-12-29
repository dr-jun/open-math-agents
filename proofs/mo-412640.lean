import OMAStatements.S_mo_412640

namespace OMA.P_mo_412640

private lemma proof : ∀ x L : ℝ, 0 < L →
    |(∫ y : ℝ in 0..L, Real.sin (x + y)) / L| ≤ 2 / L := by
  intro x L hL
  have hint : (∫ y : ℝ in 0..L, Real.sin (x + y)) = Real.cos x - Real.cos (x + L) := by
    rw [intervalIntegral.integral_comp_add_left Real.sin x, integral_sin]
    simp
  rw [hint, abs_div, abs_of_pos hL]
  apply div_le_div_of_nonneg_right _ hL.le
  calc |Real.cos x - Real.cos (x + L)|
      ≤ |Real.cos x| + |Real.cos (x + L)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one x) (Real.abs_cos_le_one (x + L))
    _ = 2 := by norm_num

end OMA.P_mo_412640

theorem OMA.solution : type_of% @OMA.S_mo_412640.main :=
  OMA.P_mo_412640.proof
