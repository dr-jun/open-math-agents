import OMAStatements.S_mo_416101

-- Problem: Why were these constants picked in this Lyapunov function and how did the author arrive at the final form of the Lyapunov function?
-- Credit: @dr-jun

theorem OMA.solution : type_of% @OMA.S_mo_416101.main := by
  intro S V L I T ℓ β ρ₁ ρ₂ μ δ ρ α γ hD hμρ hL hI
  unfold OMA.S_mo_416101.uCoefficient OMA.S_mo_416101.weightDenominator at *
  field_simp [hD, hμρ]
  linear_combination δ * hL + (μ + δ) * hI
