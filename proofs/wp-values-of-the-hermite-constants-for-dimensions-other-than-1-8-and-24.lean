import OMAStatements.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

namespace OMA.P_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

private lemma proof :
    |OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.basisMatrix.det| = 2 ∧
    (∀ u v w : ℤ, u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 →
      2 ≤ OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.latticeNorm u v w) ∧
    OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.latticeNorm 1 0 0 = 2 ∧
    (2 : ℝ) / ((|OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.basisMatrix.det| : ℤ) : ℝ) ^ (2 / 3 : ℝ) =
      (2 : ℝ) ^ (1 / 3 : ℝ) := by
  have hdet : |OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.basisMatrix.det| = 2 := by
    decide
  refine ⟨hdet, ?_, ?_, ?_⟩
  · intro u v w hne
    unfold OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.latticeNorm
    have hev : (u + v) ^ 2 + (u + w) ^ 2 + (v + w) ^ 2 =
        2 * (u ^ 2 + v ^ 2 + w ^ 2 + u * v + u * w + v * w) := by ring
    have hnn : 0 ≤ (u + v) ^ 2 + (u + w) ^ 2 + (v + w) ^ 2 := by positivity
    have hne0 : (u + v) ^ 2 + (u + w) ^ 2 + (v + w) ^ 2 ≠ 0 := by
      intro h0
      have h1 : u + v = 0 := by nlinarith
      have h2 : u + w = 0 := by nlinarith
      have h3 : v + w = 0 := by nlinarith
      rcases hne with h | h | h <;> omega
    omega
  · norm_num [OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.latticeNorm]
  · rw [hdet]
    push_cast
    rw [div_eq_iff (by positivity), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num

end OMA.P_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

theorem OMA.solution : type_of% @OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.main :=
  OMA.P_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.proof
