import OMAStatements.S_mo_337793

namespace OMA.P_mo_337793

private lemma fib_three_mul_even (n : ℕ) : Even (Nat.fib (3 * n)) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + Nat.fib (3 * k + 1), ?_⟩
    rw [show 3 * (k + 1) = 3 * k + 3 by omega,
        Nat.fib_add_two, Nat.fib_add_two]
    omega

private lemma proof : Filter.Tendsto
    (fun n : ℕ => Real.cos (Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n)))
    Filter.atTop (nhds 1) := by
  have heq : (fun n : ℕ => Real.cos (Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n))) =
      fun n : ℕ => Real.cos (Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n)) := by
    funext n
    obtain ⟨m, hm⟩ := fib_three_mul_even n
    have hbinet := Real.coe_fib_eq (3 * n)
    have hsq5ne : (Real.sqrt 5 : ℝ) ≠ 0 := by positivity
    have hdiff : Real.goldenRatio ^ (3 * n) =
        Real.goldenConj ^ (3 * n) + Real.sqrt 5 * (Nat.fib (3 * n) : ℝ) := by
      have h1 : (Nat.fib (3 * n) : ℝ) * Real.sqrt 5 =
          Real.goldenRatio ^ (3 * n) - Real.goldenConj ^ (3 * n) := by
        rw [hbinet]
        field_simp [hsq5ne]
      linarith
    have harg : Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n) =
        Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n) + (m : ℤ) * (2 * Real.pi) := by
      rw [hdiff, hm]
      push_cast
      field_simp [hsq5ne]
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [heq]
  have hψ_lt : |Real.goldenConj| < 1 := by
    rw [Real.goldenConj, abs_lt]
    have h1 : (2 : ℝ) < Real.sqrt 5 := by
      have : (2 : ℝ) ^ 2 < 5 := by norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
    have h2 : Real.sqrt 5 < 3 := by
      have : (5 : ℝ) < 3 ^ 2 := by norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
    constructor <;> linarith
  have hpow : Filter.Tendsto (fun n : ℕ => Real.goldenConj ^ (3 * n)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hψ_lt
    exact h1.comp (Filter.tendsto_atTop_atTop_of_monotone (fun a b hab => by omega)
      (fun b => ⟨b, by omega⟩))
  have hmul : Filter.Tendsto (fun n : ℕ => Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n))
      Filter.atTop (nhds 0) := by
    simpa using hpow.const_mul (Real.pi / Real.sqrt 5)
  rw [show (1 : ℝ) = Real.cos 0 by simp]
  exact (Real.continuous_cos.tendsto 0).comp hmul

end OMA.P_mo_337793

theorem OMA.solution : type_of% @OMA.S_mo_337793.main :=
  OMA.P_mo_337793.proof
