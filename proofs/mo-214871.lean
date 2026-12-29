import OMAStatements.S_mo_214871

namespace OMA.P_mo_214871

private lemma proof :
    (∀ x₁ x₂ y₁ y₂ : ℝ, x₁ ^ 2 + x₂ ^ 2 ≤ 1 → y₁ ^ 2 + y₂ ^ 2 ≤ 1 →
      (x₁ + y₁) ^ 2 + (x₂ + y₂) ^ 2 ≤ 2 ∨ (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 ≤ 2) ∧
    (∀ m : ℝ, m < 2 → ¬ ((1 + 0 : ℝ) ^ 2 + (0 + 1) ^ 2 ≤ m ∨ (1 - 0 : ℝ) ^ 2 + (0 - 1) ^ 2 ≤ m)) := by
  constructor
  · intro x₁ x₂ y₁ y₂ hx hy
    by_cases h : x₁ * y₁ + x₂ * y₂ ≤ 0
    · left; nlinarith
    · right; nlinarith
  · intro m hm h
    rcases h with h | h <;> linarith

end OMA.P_mo_214871

theorem OMA.solution : type_of% @OMA.S_mo_214871.main :=
  OMA.P_mo_214871.proof
