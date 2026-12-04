import OMAStatements.S_mo_378330

theorem OMA.solution : type_of% @OMA.S_mo_378330.main := by
  intro a b C u hu
  constructor
  · intro budget
    refine ⟨fun x => ∫ t in a..x, u t, by simp, budget, ?_⟩
    intro x
    exact intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable a x)
      hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  · rintro ⟨z, za, zb, hz⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hz t)
      (hu.intervalIntegrable a b), zb, za, sub_zero]
