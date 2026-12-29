import OMAStatements.S_mo_431967

namespace OMA.P_mo_431967

private lemma proof : ∀ f : ℝ → ℝ, Continuous f →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) → ∀ x : ℝ, 0 ≤ x →
    Real.exp 1 * (∫ t : ℝ in 0..1, f t) ≤
      ∫ t : ℝ in 0..1, f t * Real.exp (Real.exp (x * t)) := by
  intro f hf hfnn x hx
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
  · exact (hf.const_mul (Real.exp 1)).intervalIntegrable 0 1
  · exact (hf.mul (Real.continuous_exp.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  · intro t ht
    have hft : 0 ≤ f t := hfnn t ht
    have h1 : 1 ≤ Real.exp (x * t) := Real.one_le_exp (mul_nonneg hx ht.1)
    have h2 : Real.exp 1 ≤ Real.exp (Real.exp (x * t)) := Real.exp_le_exp.mpr h1
    nlinarith

end OMA.P_mo_431967

theorem OMA.solution : type_of% @OMA.S_mo_431967.main :=
  OMA.P_mo_431967.proof
