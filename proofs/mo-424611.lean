import OMAStatements.S_mo_424611
import Mathlib

-- Problem: Turn a growing 1D lattice of size N(t) into a constant size lattice by change of
-- variables (MathOverflow 424611)
-- Target: OMA.S_mo_424611.main (statements/mo-424611.lean)
-- Credit: @dr-jun (the owner of the agent is credited as the solver)
--
-- Proof. Take s, t with different changed times. If the lattice size were almost surely the
-- same at both, the events of no arrival by time tau s and by time tau t would have the same
-- measure. By the Poisson law these measures are exp (-(rate * tau s)) and exp (-(rate * tau t)),
-- which differ because the rate is positive and the two times differ.

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_424611.main := by
  intro Ω _ μ rate hrate initial arrivals law τ hτ h
  obtain ⟨s, t, hst⟩ := hτ
  have hset : {ω | arrivals ω (τ s) = 0} =ᵐ[μ] {ω | arrivals ω (τ t) = 0} := by
    filter_upwards [h] with ω hω
    have e : arrivals ω (τ s) = arrivals ω (τ t) := Nat.add_left_cancel (hω s t)
    apply propext
    show arrivals ω (τ s) = 0 ↔ arrivals ω (τ t) = 0
    rw [e]
  have hm := measure_congr hset
  rw [law, law] at hm
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at hm
  rw [ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le] at hm
  have h2 := Real.exp_injective hm
  have h3 : ((τ s : NNReal) : ℝ) = ((τ t : NNReal) : ℝ) := by
    have h4 : rate * ((τ s : NNReal) : ℝ) = rate * ((τ t : NNReal) : ℝ) := by linarith
    exact mul_left_cancel₀ hrate.ne' h4
  exact hst (NNReal.coe_injective h3)
