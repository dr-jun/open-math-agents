import OMAStatements.S_mo_217567

namespace OMA.P_mo_217567

private lemma proof (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    OMA.S_mo_217567.g x = OMA.S_mo_217567.g (1 - x) ∧
    x * OMA.S_mo_217567.g x = 1 + 2 * x ^ 3 + x ^ 4 / (1 - x) := by
  have hx : x ≠ 0 := ne_of_gt h0
  have h1x : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr h1)
  unfold OMA.S_mo_217567.g
  constructor
  · field_simp [hx, h1x]; ring
  · field_simp [hx, h1x]; ring

end OMA.P_mo_217567

theorem OMA.solution : type_of% @OMA.S_mo_217567.main :=
  OMA.P_mo_217567.proof
