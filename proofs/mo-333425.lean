import OMAStatements.S_mo_333425

namespace OMA.P_mo_333425

open OMA.S_mo_333425

private lemma proof :
    (∀ p : AngleCircle × AngleCircle, (flow 1 p).1 = p.1) ∧
    (∀ (p : AngleCircle × AngleCircle) (t : ℝ), 0 < t → flow t p ≠ p) := by
  constructor
  · intro p
    simp [flow, AddCircle.coe_period]
  · intro p t ht heq
    have h1 : (t : AngleCircle) = 0 := by
      have := congrArg Prod.fst heq
      simpa [flow] using this
    have h2 : ((Real.sqrt 2 * t : ℝ) : AngleCircle) = 0 := by
      have := congrArg Prod.snd heq
      simpa [flow] using this
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h1
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h2
    simp only [zsmul_one] at hm hk
    have hm_ne : (m : ℝ) ≠ 0 := by rw [hm]; exact ht.ne'
    have hrat : Real.sqrt 2 = ((k : ℚ) / (m : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff hm_ne, hm]
      exact hk.symm
    exact irrational_sqrt_two ⟨(k : ℚ) / (m : ℚ), by simpa using hrat.symm⟩

end OMA.P_mo_333425

theorem OMA.solution : type_of% @OMA.S_mo_333425.main :=
  OMA.P_mo_333425.proof
