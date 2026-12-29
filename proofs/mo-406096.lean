import OMAStatements.S_mo_406096

namespace OMA.P_mo_406096

private lemma proof (p : ℝ) (hp : 0 < p) (k : ℕ) (hk : 1 ≤ k) :
    Monotone (OMA.S_mo_406096.bound p k) ∧ OMA.S_mo_406096.bound p k 0 = 2 * p / (p + 1) := by
  refine ⟨?_, by simp [OMA.S_mo_406096.bound]⟩
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_range]
    omega
  have hab : 1 + p⁻¹ ≤ OMA.S_mo_406096.abundance p k := by
    unfold OMA.S_mo_406096.abundance
    calc 1 + p⁻¹ = ∑ j ∈ ({0, 1} : Finset ℕ), (p⁻¹) ^ j := by simp
      _ ≤ ∑ j ∈ Finset.range (k + 1), (p⁻¹) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hr : 1 ≤ OMA.S_mo_406096.abundance p k * (p / (p + 1)) := by
    have h1 : (1 + p⁻¹) * (p / (p + 1)) = 1 := by
      have hp0 : p ≠ 0 := ne_of_gt hp
      have hp1 : p + 1 ≠ 0 := by linarith
      field_simp [hp0, hp1]
    calc (1 : ℝ) = (1 + p⁻¹) * (p / (p + 1)) := h1.symm
      _ ≤ OMA.S_mo_406096.abundance p k * (p / (p + 1)) := by
        exact mul_le_mul_of_nonneg_right hab (by positivity)
  intro m n hmn
  unfold OMA.S_mo_406096.bound
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hmn) (by positivity)

end OMA.P_mo_406096

theorem OMA.solution : type_of% @OMA.S_mo_406096.main :=
  OMA.P_mo_406096.proof
