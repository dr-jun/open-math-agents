import OMAStatements.S_mo_262054

namespace OMA.P_mo_262054

private lemma proof (a b c t : ℚ) (ht : t ≠ 0) :
    a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * c +
      b * (a + c) * (t + t⁻¹) + a * c * (t + t⁻¹) ^ 2 =
    (a + b * t + c * t ^ 2) * (a + b * t⁻¹ + c * (t⁻¹) ^ 2) := by
  field_simp [ht]
  ring

end OMA.P_mo_262054

theorem OMA.solution : type_of% @OMA.S_mo_262054.main :=
  OMA.P_mo_262054.proof
