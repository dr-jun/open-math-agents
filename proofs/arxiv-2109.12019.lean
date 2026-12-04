import OMAStatements.S_arxiv_2109_12019

open MeasureTheory OMA.S_arxiv_2109_12019
open scoped BigOperators

private lemma entropyDensity_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ entropyDensity x y := by
  unfold entropyDensity
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [hy.le]
  · have hlog : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hxpos)
    have hinv : Real.log (y / x) = -Real.log (x / y) := by
      rw [← inv_div, Real.log_inv]
    rw [hinv] at hlog
    have hmul : x * (-Real.log (x / y)) ≤ x * (y / x - 1) :=
      mul_le_mul_of_nonneg_left hlog hxpos.le
    have hsimp : x * (y / x - 1) = y - x := by
      field_simp [hxpos.ne']
    linarith

private lemma one_le_two_mul_log_two : (1 : ℝ) ≤ 2 * Real.log 2 := by
  have hexp : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by
    have h := Real.exp_one_lt_d9
    norm_num at h ⊢
    linarith
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  exact hlog

private lemma le_two_mul_entropyDensity_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x ≤ 2 * (entropyDensity x y + y) := by
  unfold entropyDensity
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp; linarith
  · have ht : 0 < x / y := div_pos hxpos hy
    have hlog : Real.log (2 / (x / y)) ≤ 2 / (x / y) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos two_pos ht)
    rw [Real.log_div two_ne_zero ht.ne'] at hlog
    have hmul : 2 * x * (Real.log 2 - Real.log (x / y)) ≤ 2 * x * (2 / (x / y) - 1) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have hsimp : 2 * x * (2 / (x / y) - 1) = 4 * y - 2 * x := by
      field_simp [hxpos.ne', hy.ne']
      ring
    have hlog2 : x ≤ 2 * Real.log 2 * x := by
      nlinarith [one_le_two_mul_log_two]
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_12019.main := by
  intro X _ μ _ I _ u uInf hu hu_nn huInf hint i
  have hnorm_ae : ∀ᵐ x ∂μ, ‖u i x‖ = u i x := by
    filter_upwards [hu_nn i] with x hx
    exact Real.norm_of_nonneg hx
  have hnorm_eq : (∫ x, ‖u i x‖ ∂μ) = ∫ x, u i x ∂μ := integral_congr_ae hnorm_ae
  have hdom_int : Integrable (fun x => 2 * (entropyDensity (u i x) (uInf i) + uInf i)) μ :=
    ((hint i).add (integrable_const (uInf i))).const_mul 2
  have hu_int : Integrable (u i) μ := by
    refine hdom_int.mono' (hu i).aestronglyMeasurable ?_
    filter_upwards [hu_nn i] with x hx
    rw [Real.norm_of_nonneg hx]
    exact le_two_mul_entropyDensity_add hx (huInf i)
  have hle_single :
      (∫ x, u i x ∂μ) ≤ 2 * ((∫ x, entropyDensity (u i x) (uInf i) ∂μ) + uInf i) := by
    have h1 : (∫ x, u i x ∂μ) ≤ ∫ x, 2 * (entropyDensity (u i x) (uInf i) + uInf i) ∂μ := by
      refine integral_mono_ae hu_int hdom_int ?_
      filter_upwards [hu_nn i] with x hx
      exact le_two_mul_entropyDensity_add hx (huInf i)
    rw [integral_const_mul, integral_add (hint i) (integrable_const (uInf i)), integral_const] at h1
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h1
    exact h1
  have hent_nn : ∀ j : I, 0 ≤ ∫ x, entropyDensity (u j x) (uInf j) ∂μ := by
    intro j
    refine integral_nonneg_of_ae ?_
    filter_upwards [hu_nn j] with x hx
    exact entropyDensity_nonneg hx (huInf j)
  have hsum_ent :
      (∫ x, entropyDensity (u i x) (uInf i) ∂μ) ≤
        ∑ j : I, ∫ x, entropyDensity (u j x) (uInf j) ∂μ :=
    Finset.single_le_sum (f := fun j => ∫ x, entropyDensity (u j x) (uInf j) ∂μ)
      (fun j _ => hent_nn j) (Finset.mem_univ i)
  have hsum_inf : uInf i ≤ ∑ j : I, uInf j :=
    Finset.single_le_sum (f := uInf) (fun j _ => (huInf j).le) (Finset.mem_univ i)
  exact ⟨hnorm_eq, by linarith⟩
