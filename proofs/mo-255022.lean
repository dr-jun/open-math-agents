import OMAStatements.S_mo_255022

namespace OMA.P_mo_255022

private lemma proof (p q x y z : ℂ) (h1 : p + q * x * y - y ≠ 0) (h2 : p + q * x * y - x ≠ 0) :
    OMA.S_mo_255022.S p q x y * OMA.S_mo_255022.S p q y x = 1 ∧
    OMA.S_mo_255022.S p q x y * OMA.S_mo_255022.S p q x z * OMA.S_mo_255022.S p q y z =
      OMA.S_mo_255022.S p q y z * OMA.S_mo_255022.S p q x z * OMA.S_mo_255022.S p q x y := by
  constructor
  · unfold OMA.S_mo_255022.S
    have h1' : p + q * y * x - y ≠ 0 := by rw [mul_right_comm q y x]; exact h1
    have h2' : p + q * y * x - x ≠ 0 := by rw [mul_right_comm q y x]; exact h2
    field_simp [h1, h2, h1', h2']
  · ring

end OMA.P_mo_255022

theorem OMA.solution : type_of% @OMA.S_mo_255022.main :=
  OMA.P_mo_255022.proof
