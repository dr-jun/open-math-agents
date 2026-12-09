import OMAStatements.S_mo_424611

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_424611.main := by
  intro Ω _ μ rate hrate initial arrivals hlaw τ ⟨s, t, hne⟩ hconst
  have hae : ∀ᵐ ω ∂μ, arrivals ω (τ s) = arrivals ω (τ t) :=
    hconst.mono fun ω h => Nat.add_left_cancel (h s t)
  have hset : ({ω | arrivals ω (τ s) = 0} : Set Ω) =ᵐ[μ] {ω | arrivals ω (τ t) = 0} :=
    hae.mono fun ω h => by
      change (arrivals ω (τ s) = 0) = (arrivals ω (τ t) = 0)
      rw [h]
  have hmeas : μ {ω | arrivals ω (τ s) = 0} = μ {ω | arrivals ω (τ t) = 0} :=
    measure_congr hset
  rw [hlaw (τ s) 0, hlaw (τ t) 0] at hmeas
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at hmeas
  have hexp : Real.exp (-(rate * (τ s : ℝ))) = Real.exp (-(rate * (τ t : ℝ))) :=
    (ENNReal.ofReal_eq_ofReal_iff (Real.exp_nonneg _) (Real.exp_nonneg _)).mp hmeas
  have hmul : -(rate * (τ s : ℝ)) = -(rate * (τ t : ℝ)) := Real.exp_injective hexp
  have hval : (τ s : ℝ) = (τ t : ℝ) := by
    have h1 : rate * (τ s : ℝ) = rate * (τ t : ℝ) := neg_inj.mp hmul
    exact mul_left_cancel₀ (ne_of_gt hrate) h1
  exact hne (Subtype.ext hval)
