import OMAStatements.S_mo_381382

namespace OMA.P_mo_381382

private lemma proof : ∀ t s : ℝ, 0 < t →
    let u := 2*t; let v := 1-t^2; let w := 1+t^2
    let a := 1/(1+t^2); let b := 1/(1+t)^2
    w*a = 1 ∧ (u+w)*b = 1 ∧
    ((1-s)*(u*a)+s*(u*b))^2 + ((1-s)*(v*a)+s*(v*b))^2 =
      ((1-s)*(w*a)+s*(w*b))^2 := by
  intro t s ht
  dsimp only
  have h1 : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have h2 : (1 + t) ^ 2 ≠ 0 := by positivity
  refine ⟨by field_simp [h1], ?_, ?_⟩
  · field_simp [h2]; ring
  · field_simp [h1, h2]; ring

end OMA.P_mo_381382

theorem OMA.solution : type_of% @OMA.S_mo_381382.main :=
  OMA.P_mo_381382.proof
