import OMAStatements.S_mo_331213

namespace OMA.P_mo_331213

private lemma proof : ∀ (p₁ p₂ u₁ φ φ₁ : ℝ), 0 ≤ φ → 0 ≤ p₂ →
    p₁ * u₁ * φ₁ ≤ u₁ * (φ₁ * p₁ + φ * p₂ * u₁) := by
  intro p₁ p₂ u₁ φ φ₁ hφ hp₂
  nlinarith [mul_nonneg hφ hp₂, sq_nonneg u₁]

end OMA.P_mo_331213

theorem OMA.solution : type_of% @OMA.S_mo_331213.main :=
  OMA.P_mo_331213.proof
