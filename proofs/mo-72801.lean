import OMAStatements.S_mo_72801

namespace OMA.P_mo_72801

private lemma proof (x₁ x₂ y₁ y₂ : ℚ) (h1 : x₁ ≠ x₂) (h2 : x₁ ≠ y₁) :
    (y₁ - x₂) / (x₁ - x₂) + (y₁ - x₁) / (x₂ - x₁) = 1 ∧
    (y₂ - x₂) / (x₁ - x₂) + (y₂ - x₁) / (x₂ - x₁) = 1 ∧
    (y₁ - x₂) / (x₁ - x₂) * (x₁ - y₁) + (y₁ - x₁) / (x₂ - x₁) * (x₂ - y₂) =
      (y₁ - y₂) / (x₁ - x₂) * (x₁ - y₁) ∧
    (y₂ - x₂) / (x₁ - x₂) * (x₁ - y₁) + (y₂ - x₁) / (x₂ - x₁) * (x₂ - y₂) =
      (y₁ - y₂) / (x₁ - x₂) * (x₂ - y₂) ∧ x₁ - y₁ ≠ 0 := by
  have hd1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h1
  have hd2 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr h1.symm
  refine ⟨by field_simp [hd1, hd2]; ring, by field_simp [hd1, hd2]; ring,
    by field_simp [hd1, hd2]; ring, by field_simp [hd1, hd2]; ring, sub_ne_zero.mpr h2⟩

end OMA.P_mo_72801

theorem OMA.solution : type_of% @OMA.S_mo_72801.main :=
  OMA.P_mo_72801.proof
