import OMAStatements.S_mo_172837

namespace OMA.P_mo_172837

private lemma proof (a b d₁ d₂ d₃ : ℚ) :
    Matrix.det ((OMA.S_mo_172837.perturbedPath a b d₁ d₂ d₃).submatrix ![1, 2] ![1, 2]) =
      a * b + a * d₃ + b * d₂ + b * d₃ + d₂ * d₃ := by
  rw [Matrix.det_fin_two]
  change (a + b + d₂) * (b + d₃) - (-b) * (-b) = _
  ring

end OMA.P_mo_172837

theorem OMA.solution : type_of% @OMA.S_mo_172837.main :=
  OMA.P_mo_172837.proof
