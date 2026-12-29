import OMAStatements.S_mo_410216

namespace OMA.P_mo_410216

private lemma proof :
    let X : Polynomial ℚ := Polynomial.X
    IsCoprime (X ^ 2 - 2) (2 * X) ∧
    ((X ^ 2 - 2) ^ 2 + (2 * X) ^ 2 = (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2)) ∧
    ¬ IsUnit (X ^ 2 - 2 * X + 2) ∧ ¬ IsUnit (X ^ 2 + 2 * X + 2) := by
  dsimp only
  refine ⟨⟨-Polynomial.C (1 / 2 : ℚ), Polynomial.C (1 / 4 : ℚ) * Polynomial.X, ?_⟩,
          by ring, ?_, ?_⟩
  · have h1 : Polynomial.C (1 / 2 : ℚ) * (2 : Polynomial ℚ) = 1 := by
      rw [show (2 : Polynomial ℚ) = Polynomial.C 2 by exact (Polynomial.C_ofNat 2).symm, ← map_mul]
      norm_num
    have h2 : Polynomial.C (1 / 4 : ℚ) * (2 : Polynomial ℚ) = Polynomial.C (1 / 2 : ℚ) := by
      rw [show (2 : Polynomial ℚ) = Polynomial.C 2 by exact (Polynomial.C_ofNat 2).symm, ← map_mul]
      norm_num
    linear_combination h1 + h2 * (Polynomial.X : Polynomial ℚ) ^ 2
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h2 : ((Polynomial.X : Polynomial ℚ) ^ 2 - 2 * Polynomial.X + 2).natDegree = 2 := by
      compute_degree!
    omega
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h2 : ((Polynomial.X : Polynomial ℚ) ^ 2 + 2 * Polynomial.X + 2).natDegree = 2 := by
      compute_degree!
    omega

end OMA.P_mo_410216

theorem OMA.solution : type_of% @OMA.S_mo_410216.main :=
  OMA.P_mo_410216.proof
