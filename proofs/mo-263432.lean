import OMAStatements.S_mo_263432

namespace OMA.P_mo_263432

private lemma proof :
    (∀ x y : ℝ, (x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 ≤ 1 / 4 →
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1) ∧
    (∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ x₁ → x₁ ≤ 1 → 0 ≤ y₁ → y₁ ≤ 1 →
      0 ≤ x₂ → x₂ ≤ 1 → 0 ≤ y₂ → y₂ ≤ 1 →
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 ≤ 2) ∧
    ((1 : ℝ) - 0) ^ 2 + (1 - 0) ^ 2 = 2 := by
  refine ⟨fun x y h => ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
    fun x₁ y₁ x₂ y₂ h1 h2 h3 h4 h5 h6 h7 h8 => by nlinarith, by norm_num⟩

end OMA.P_mo_263432

theorem OMA.solution : type_of% @OMA.S_mo_263432.main :=
  OMA.P_mo_263432.proof
