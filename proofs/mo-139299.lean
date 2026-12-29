import OMAStatements.S_mo_139299

namespace OMA.P_mo_139299

private lemma proof : ∃ t : ℝ, t ^ 2 + t ^ 2 = 1 ∧
    ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      x ^ 2 + x * y + y ^ 2 ≤ t ^ 2 + t * t + t ^ 2 := by
  refine ⟨1 / Real.sqrt 2, ?_, ?_⟩
  · have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hpos]
    nlinarith [hsq]
  · intro x y hxy
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : Real.sqrt 2 ≠ 0 := by positivity
    have hrhs : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) * (1 / Real.sqrt 2) +
        (1 / Real.sqrt 2) ^ 2 = 3 / 2 := by
      field_simp [hpos]
      nlinarith [hsq]
    rw [hrhs]
    nlinarith [sq_nonneg (x - y)]

end OMA.P_mo_139299

theorem OMA.solution : type_of% @OMA.S_mo_139299.main :=
  OMA.P_mo_139299.proof
