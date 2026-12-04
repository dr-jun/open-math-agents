import OMAStatements.S_arxiv_2111_02731

-- Problem: A compound Poisson perspective of Ewens-Pitman sampling model
-- Credit: @dr-jun

namespace OMA.Proof_arxiv_2111_02731

open MeasureTheory Set Real OMA.S_arxiv_2111_02731

private lemma hermite_upper {m : ℕ} (hm : 0 < m) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    hermite m ℓ ≤ (2 : ℝ) ^ ((m : ℝ) / 2 - 1) / (m - 1).factorial * Gamma ((m : ℝ) / 2) := by
  have hs : (0 : ℝ) < (m : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hm) (by norm_num)
  have hgi : IntegrableOn (fun x : ℝ => exp (-x) * x ^ ((m : ℝ) / 2 - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent hs
  have hle_ae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      (exp (-x) * x ^ ((m : ℝ) / 2 - 1)) * exp (-(ℓ * sqrt (2 * x))) ≤
        exp (-x) * x ^ ((m : ℝ) / 2 - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have h1 : 0 ≤ exp (-x) * x ^ ((m : ℝ) / 2 - 1) := by positivity
    have h2 : exp (-(ℓ * sqrt (2 * x))) ≤ 1 := by
      rw [exp_le_one_iff]
      have : 0 ≤ ℓ * sqrt (2 * x) := by positivity
      linarith
    exact mul_le_of_le_one_right h1 h2
  have hfi : IntegrableOn (fun x : ℝ =>
      (exp (-x) * x ^ ((m : ℝ) / 2 - 1)) * exp (-(ℓ * sqrt (2 * x)))) (Ioi 0) volume := by
    refine hgi.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have h1 : 0 ≤ exp (-x) * x ^ ((m : ℝ) / 2 - 1) := by positivity
    have h2 : exp (-(ℓ * sqrt (2 * x))) ≤ 1 := by
      rw [exp_le_one_iff]
      have : 0 ≤ ℓ * sqrt (2 * x) := by positivity
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right h1 h2
  have hint := integral_mono_ae hfi hgi hle_ae
  rw [← Real.Gamma_eq_integral hs] at hint
  rw [hermite, if_neg (ne_of_gt hm)]
  exact mul_le_mul_of_nonneg_left hint (by positivity)

private lemma hermite_three_lower {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    sqrt (2 * π) / 4 - ℓ ≤ hermite 3 ℓ := by
  have hs1 : (0 : ℝ) < (3 : ℝ) / 2 := by norm_num
  have hs2 : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hg1 : IntegrableOn (fun x : ℝ => exp (-x) * x ^ ((3 : ℝ) / 2 - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent hs1
  have hg2 : IntegrableOn (fun x : ℝ => exp (-x) * x ^ ((2 : ℝ) - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent hs2
  have hfi : IntegrableOn (fun x : ℝ =>
      (exp (-x) * x ^ ((3 : ℝ) / 2 - 1)) * exp (-(ℓ * sqrt (2 * x)))) (Ioi 0) volume := by
    refine hg1.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have h1 : 0 ≤ exp (-x) * x ^ ((3 : ℝ) / 2 - 1) := by positivity
    have h2 : exp (-(ℓ * sqrt (2 * x))) ≤ 1 := by
      rw [exp_le_one_iff]
      have : 0 ≤ ℓ * sqrt (2 * x) := by positivity
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right h1 h2
  have hle_ae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      exp (-x) * x ^ ((3 : ℝ) / 2 - 1) - (ℓ * sqrt 2) * (exp (-x) * x ^ ((2 : ℝ) - 1)) ≤
        (exp (-x) * x ^ ((3 : ℝ) / 2 - 1)) * exp (-(ℓ * sqrt (2 * x))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have hexp : 1 - ℓ * sqrt (2 * x) ≤ exp (-(ℓ * sqrt (2 * x))) := by
      linarith [Real.add_one_le_exp (-(ℓ * sqrt (2 * x)))]
    have hmul := mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ exp (-x) * x ^ ((3 : ℝ) / 2 - 1) by positivity)
    have hpow : x ^ ((3 : ℝ) / 2 - 1) * sqrt (2 * x) = sqrt 2 * x ^ ((2 : ℝ) - 1) := by
      rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
        rpow_one, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← sqrt_eq_rpow,
        mul_left_comm, mul_self_sqrt hx0.le]
    calc exp (-x) * x ^ ((3 : ℝ) / 2 - 1) - (ℓ * sqrt 2) * (exp (-x) * x ^ ((2 : ℝ) - 1))
        = exp (-x) * x ^ ((3 : ℝ) / 2 - 1) * (1 - ℓ * sqrt (2 * x)) := by
          linear_combination ℓ * exp (-x) * hpow
      _ ≤ (exp (-x) * x ^ ((3 : ℝ) / 2 - 1)) * exp (-(ℓ * sqrt (2 * x))) := hmul
  have hsub : IntegrableOn (fun x : ℝ =>
      exp (-x) * x ^ ((3 : ℝ) / 2 - 1) - (ℓ * sqrt 2) * (exp (-x) * x ^ ((2 : ℝ) - 1)))
      (Ioi 0) volume := hg1.sub (hg2.const_mul (ℓ * sqrt 2))
  have hint := integral_mono_ae hsub hfi hle_ae
  have hsplit : (∫ x in Ioi (0 : ℝ),
      (exp (-x) * x ^ ((3 : ℝ) / 2 - 1) - (ℓ * sqrt 2) * (exp (-x) * x ^ ((2 : ℝ) - 1)))) =
      Gamma ((3 : ℝ) / 2) - (ℓ * sqrt 2) * Gamma (2 : ℝ) := by
    rw [integral_sub hg1 (hg2.const_mul (ℓ * sqrt 2)), integral_const_mul,
      ← Real.Gamma_eq_integral hs1, ← Real.Gamma_eq_integral hs2]
  rw [hsplit] at hint
  have hG1 : Gamma ((3 : ℝ) / 2) = sqrt π / 2 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hG2 : Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hG1, hG2] at hint
  rw [hermite, if_neg (by decide)]
  have hcoef : (2 : ℝ) ^ ((3 : ℝ) / 2 - 1) / ↑((3 - 1).factorial) = sqrt 2 / 2 := by
    rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← sqrt_eq_rpow]
    norm_num
  push_cast
  rw [hcoef]
  have hmul := mul_le_mul_of_nonneg_left hint (show (0 : ℝ) ≤ sqrt 2 / 2 by positivity)
  have hsq2 : sqrt 2 * sqrt 2 = 2 := mul_self_sqrt (by norm_num)
  have hsq2pi : sqrt 2 * sqrt π = sqrt (2 * π) := (sqrt_mul (by norm_num) π).symm
  calc sqrt (2 * π) / 4 - ℓ
      = sqrt 2 / 2 * (sqrt π / 2 - ℓ * sqrt 2 * 1) := by
        rw [← hsq2pi]
        linear_combination ℓ * hsq2 / 2
    _ ≤ sqrt 2 / 2 * ∫ x in Ioi 0,
        (exp (-x) * x ^ ((3 : ℝ) / 2 - 1)) * exp (-(ℓ * sqrt (2 * x))) := hmul

private lemma cp_quad_nonneg (ℓ z : ℝ) (hz : 0 < z) :
    0 ≤ ℓ ^ 2 * cpWeight (1 / 2) 3 z 1 - 2 * ℓ * cpWeight (1 / 2) 3 z 2 +
      cpWeight (1 / 2) 3 z 3 := by
  let D : ℝ := (3 / 8 : ℝ) * z + (3 / 8 : ℝ) * z ^ 2 + (1 / 8 : ℝ) * z ^ 3
  have hD : 0 < D := by dsimp [D]; positivity
  have hsum : (∑ j ∈ Finset.range 4, factorialCoefficient (1 / 2) 3 j * z ^ j) = D := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      factorialCoefficient, D]
    norm_num
  simp only [cpWeight]
  rw [hsum]
  have hsq : 0 ≤ (z / 2 / D) * (ℓ - z / 2) ^ 2 := by positivity
  calc (0 : ℝ) ≤ (z / 2 / D) * (ℓ - z / 2) ^ 2 := hsq
    _ = ℓ ^ 2 * ((1 / 2 * z) ^ 1 / D) - 2 * ℓ * ((1 / 2 * z) ^ 2 / D) +
        (1 / 2 * z) ^ 3 / D := by ring

end OMA.Proof_arxiv_2111_02731

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2111_02731.main) := by
  intro hmain
  have hℓ : (0 : ℝ) < 1 / 100 := by norm_num
  have hst : OMA.S_arxiv_2111_02731.StableDensity (1 / 2) OMA.S_arxiv_2111_02731.levyDensity := by
    simp [OMA.S_arxiv_2111_02731.StableDensity]
  have hγpos : ∀ᵐ x ∂(MeasureTheory.Measure.dirac ((1 : ℝ) / 100)), 0 < x := by
    simp
  obtain ⟨μ, _, hμpos, _, hrep⟩ := hmain (1 / 2) OMA.S_arxiv_2111_02731.levyDensity
    (by norm_num) (by norm_num) hst (MeasureTheory.Measure.dirac ((1 : ℝ) / 100))
    inferInstance hγpos 3 (by decide)
  obtain ⟨hi1, he1⟩ := hrep 1 (by decide) (by decide)
  obtain ⟨hi2, he2⟩ := hrep 2 (by decide) (by decide)
  obtain ⟨hi3, he3⟩ := hrep 3 (by decide) (by decide)
  rw [MeasureTheory.integral_dirac] at he1 he2 he3
  have hnonneg : 0 ≤ ∫ z, (((1 : ℝ) / 100) ^ 2 * OMA.S_arxiv_2111_02731.cpWeight (1 / 2) 3 z 1 -
      2 * ((1 : ℝ) / 100) * OMA.S_arxiv_2111_02731.cpWeight (1 / 2) 3 z 2 +
      OMA.S_arxiv_2111_02731.cpWeight (1 / 2) 3 z 3) ∂μ := by
    apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [hμpos] with z hz
    exact OMA.Proof_arxiv_2111_02731.cp_quad_nonneg (1 / 100) z hz
  have hi1c : MeasureTheory.Integrable
      (fun z => ((1 : ℝ) / 100) ^ 2 * OMA.S_arxiv_2111_02731.cpWeight (1 / 2) 3 z 1) μ :=
    hi1.const_mul _
  have hi2c : MeasureTheory.Integrable
      (fun z => 2 * ((1 : ℝ) / 100) * OMA.S_arxiv_2111_02731.cpWeight (1 / 2) 3 z 2) μ :=
    hi2.const_mul _
  have hi12 : MeasureTheory.Integrable
      (fun z => ((1 : ℝ) / 100) ^ 2 * OMA.S_arxiv_2111_02731.cpWeight (1 / 2) 3 z 1 -
        2 * ((1 : ℝ) / 100) * OMA.S_arxiv_2111_02731.cpWeight (1 / 2) 3 z 2) μ :=
    hi1c.sub hi2c
  have heval : ∫ z, (((1 : ℝ) / 100) ^ 2 * OMA.S_arxiv_2111_02731.cpWeight (1 / 2) 3 z 1 -
      2 * ((1 : ℝ) / 100) * OMA.S_arxiv_2111_02731.cpWeight (1 / 2) 3 z 2 +
      OMA.S_arxiv_2111_02731.cpWeight (1 / 2) 3 z 3) ∂μ =
      ((1 : ℝ) / 100) ^ 2 *
        OMA.S_arxiv_2111_02731.pkWeight (1 / 2) OMA.S_arxiv_2111_02731.levyDensity (1 / 100) 3 1 -
      2 * ((1 : ℝ) / 100) *
        OMA.S_arxiv_2111_02731.pkWeight (1 / 2) OMA.S_arxiv_2111_02731.levyDensity (1 / 100) 3 2 +
      OMA.S_arxiv_2111_02731.pkWeight (1 / 2) OMA.S_arxiv_2111_02731.levyDensity (1 / 100) 3 3 := by
    rw [MeasureTheory.integral_add hi12 hi3, MeasureTheory.integral_sub hi1c hi2c,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, ← he1, ← he2, ← he3]
  rw [heval] at hnonneg
  simp only [OMA.S_arxiv_2111_02731.pkWeight, ite_true] at hnonneg
  norm_num at hnonneg
  have h4 := OMA.Proof_arxiv_2111_02731.hermite_upper (m := 4) (by decide) hℓ.le
  have h2 := OMA.Proof_arxiv_2111_02731.hermite_upper (m := 2) (by decide) hℓ.le
  have h3 := OMA.Proof_arxiv_2111_02731.hermite_three_lower hℓ.le
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  norm_num [Real.Gamma_one, hG2] at h4 h2
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt : (178 : ℝ) / 75 < Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 178 / 75)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  linarith
