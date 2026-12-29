import OMAStatements.S_mo_345785

namespace OMA.P_mo_345785

private lemma proof : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], ∀ a b : E, ∀ R : ℝ,
    dist a b ≤ 2 * R →
    midpoint ℝ a b ∈ Metric.closedBall a R ∩ Metric.closedBall b R ∧
    Metric.closedBall (midpoint ℝ a b) (R - dist a b / 2) ⊆
      Metric.closedBall a R ∩ Metric.closedBall b R := by
  intro E _ _ a b R hR
  have hma : dist (midpoint ℝ a b) a = dist a b / 2 := by
    rw [dist_eq_norm, dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv]
    have hsub : (2 : ℝ)⁻¹ • (a + b) - a = (2 : ℝ)⁻¹ • (b - a) := by module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), norm_sub_rev]
    ring
  have hmb : dist (midpoint ℝ a b) b = dist a b / 2 := by
    rw [midpoint_comm, dist_eq_norm, dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv]
    have hsub : (2 : ℝ)⁻¹ • (b + a) - b = (2 : ℝ)⁻¹ • (a - b) := by module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, hma]; linarith
  · rw [Metric.mem_closedBall, hmb]; linarith
  · intro x hx
    rw [Metric.mem_closedBall] at hx
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall]
      have htri := dist_triangle x (midpoint ℝ a b) a
      linarith
    · rw [Metric.mem_closedBall]
      have htri := dist_triangle x (midpoint ℝ a b) b
      linarith

end OMA.P_mo_345785

theorem OMA.solution : type_of% @OMA.S_mo_345785.main :=
  OMA.P_mo_345785.proof
