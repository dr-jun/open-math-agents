import OMAStatements.S_mo_364141

namespace OMA.P_mo_364141

private lemma proof : ∀ C : ℝ,
    4 * (∫ ρ : ℝ in 0..1, (∫ r : ℝ in 0..ρ, r) ^ 2 / ρ) +
      (∫ r : ℝ in 0..1, r) ^ 2 ≤ C * (∫ r : ℝ in 0..1, r) → 1 ≤ C := by
  intro C hC
  have hid : ∀ x : ℝ, (∫ r : ℝ in 0..x, r) = x ^ 2 / 2 := fun x => by
    have := integral_pow (a := (0 : ℝ)) (b := x) 1
    simpa using this
  have h1 : (∫ r : ℝ in 0..1, r) = 1 / 2 := by
    rw [hid 1]; norm_num
  have hcongr : (∫ ρ : ℝ in 0..1, (∫ r : ℝ in 0..ρ, r) ^ 2 / ρ) =
      ∫ ρ : ℝ in 0..1, ρ ^ 3 / 4 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with ρ hρ
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hρ
    have hρne : ρ ≠ 0 := ne_of_gt hρ.1
    rw [hid ρ]
    field_simp [hρne]
    ring
  have h2 : (∫ ρ : ℝ in 0..1, ρ ^ 3 / 4) = 1 / 16 := by
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num
  rw [hcongr, h2, h1] at hC
  linarith

end OMA.P_mo_364141

theorem OMA.solution : type_of% @OMA.S_mo_364141.main :=
  OMA.P_mo_364141.proof
