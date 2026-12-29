import OMAStatements.S_mo_320639

namespace OMA.P_mo_320639

private lemma proof :
    (∀ x₁ x₂ x₃ y : ℝ,
      x₁ ^ 2 + y ^ 2 = 1 → x₂ ^ 2 + y ^ 2 = 1 → x₃ ^ 2 + y ^ 2 = 1 →
      x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃) ∧
    (∀ x ∈ ({(3 : ℝ) / 5, -3 / 5} : Finset ℝ),
      ∀ y ∈ ({(4 : ℝ) / 5, -4 / 5} : Finset ℝ), x ^ 2 + y ^ 2 = 1) := by
  constructor
  · intro x₁ x₂ x₃ y h1 h2 h3
    have e12 : (x₁ - x₂) * (x₁ + x₂) = 0 := by linarith
    have e13 : (x₁ - x₃) * (x₁ + x₃) = 0 := by linarith
    have e23 : (x₂ - x₃) * (x₂ + x₃) = 0 := by linarith
    rcases mul_eq_zero.mp e12 with h | h
    · left; linarith
    · rcases mul_eq_zero.mp e13 with h' | h'
      · right; left; linarith
      · right; right; linarith
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

end OMA.P_mo_320639

theorem OMA.solution : type_of% @OMA.S_mo_320639.main :=
  OMA.P_mo_320639.proof
