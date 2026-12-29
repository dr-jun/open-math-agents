import OMAStatements.S_mo_315834

namespace OMA.P_mo_315834

private noncomputable def f (x : ℝ) : ℝ :=
  1 - Real.cos x + (1 / 2 : ℝ) * (x ^ 2 / (1 + x ^ 2))

private noncomputable def df (x : ℝ) : ℝ :=
  Real.sin x + x / (1 + x ^ 2) ^ 2

private noncomputable def ddf (x : ℝ) : ℝ :=
  Real.cos x + (1 - 3 * x ^ 2) / (1 + x ^ 2) ^ 3

private lemma hasDeriv_f (x : ℝ) : HasDerivAt f (df x) x := by
  have hd_pos : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin x) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (t ^ 2 / (1 + t ^ 2))) (x / (1 + x ^ 2) ^ 2) x := by
    have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x :=
      (hasDerivAt_pow 2 x).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x :=
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)).congr_deriv (by ring)
    exact ((hnum.div hden hd_pos).const_mul (1 / 2 : ℝ)).congr_deriv (by field_simp [hd_pos]; ring)
  exact h1.add h2

private lemma deriv_f_eq : deriv f = df := funext fun x => (hasDeriv_f x).deriv

private lemma hasDeriv_df (x : ℝ) : HasDerivAt df (ddf x) x := by
  have hd_pos : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  have hd2 : ((1 : ℝ) + x ^ 2) ^ 2 ≠ 0 := by positivity
  have h1 := Real.hasDerivAt_sin x
  have h2 : HasDerivAt (fun t : ℝ => t / (1 + t ^ 2) ^ 2) ((1 - 3 * x ^ 2) / (1 + x ^ 2) ^ 3) x := by
    have hden : HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ 2) (2 * (1 + x ^ 2) * (2 * x)) x := by
      have hbase : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)).congr_deriv (by ring)
      exact (hbase.pow 2).congr_deriv (by ring)
    exact ((hasDerivAt_id x).div hden hd2).congr_deriv (by field_simp [hd_pos]; simp only [id_eq]; ring)
  exact h1.add h2

private lemma proof : ∃ f : ℝ → ℝ,
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
    ¬ ConvexOn ℝ Set.univ f ∧
    (∀ x : ℝ, x ≠ 0 → f 0 < f x) ∧
    (∃ x y : ℝ, x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧ IsLocalMin f x ∧ IsLocalMin f y) ∧
    (∃ M : ℝ, ∀ x, ‖deriv f x‖ ≤ M) ∧
    (∃ L : NNReal, LipschitzWith L (deriv f)) := by
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x => (hasDeriv_f x).differentiableAt
  · rw [deriv_f_eq]; exact fun x => (hasDeriv_df x).differentiableAt
  · intro hconv
    have hpi := hconv.2 (Set.mem_univ 0) (Set.mem_univ (2 * Real.pi))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add] at hpi
    have hmid : (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi := by ring
    rw [hmid] at hpi
    have hf0 : f 0 = 0 := by simp [f]
    have hfpi : 2 < f Real.pi := by
      unfold f; rw [Real.cos_pi]; have : 0 < Real.pi ^ 2 / (1 + Real.pi ^ 2) := by
        exact div_pos (sq_pos_of_pos Real.pi_pos) (by positivity)
      linarith
    have hf2pi : f (2 * Real.pi) < 1 / 2 := by
      unfold f; rw [Real.cos_two_pi]
      have : (2 * Real.pi) ^ 2 / (1 + (2 * Real.pi) ^ 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    linarith
  · intro x hx
    unfold f
    rw [Real.cos_zero]
    have hc : Real.cos x ≤ 1 := Real.cos_le_one x
    have hpos : 0 < x ^ 2 / (1 + x ^ 2) := div_pos (sq_pos_of_ne_zero hx) (by positivity)
    linarith
  · have hcont : ContinuousOn f (Set.Icc Real.pi (3 * Real.pi)) :=
      (continuous_iff_continuousAt.mpr fun x => (hasDeriv_f x).differentiableAt.continuousAt).continuousOn
    have hne : (Set.Icc Real.pi (3 * Real.pi)).Nonempty :=
      ⟨2 * Real.pi, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn hne hcont
    have hf_le : f x₀ ≤ f (2 * Real.pi) :=
      hx₀_min ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hf2pi : f (2 * Real.pi) < 1 / 2 := by
      unfold f; rw [Real.cos_two_pi]
      have : (2 * Real.pi) ^ 2 / (1 + (2 * Real.pi) ^ 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hfpi : 2 < f Real.pi := by
      unfold f; rw [Real.cos_pi]
      have : 0 < Real.pi ^ 2 / (1 + Real.pi ^ 2) := div_pos (sq_pos_of_pos Real.pi_pos) (by positivity)
      linarith
    have hf3pi : 2 < f (3 * Real.pi) := by
      unfold f
      have hc : Real.cos (3 * Real.pi) = -1 := by
        rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
      rw [hc]
      have : 0 < (3 * Real.pi) ^ 2 / (1 + (3 * Real.pi) ^ 2) :=
        div_pos (sq_pos_of_pos (by linarith [Real.pi_pos])) (by positivity)
      linarith
    have hx₀_gt : Real.pi < x₀ := lt_of_le_of_ne hx₀_mem.1 (fun e => by subst e; linarith)
    have hx₀_lt : x₀ < 3 * Real.pi := lt_of_le_of_ne hx₀_mem.2 (fun e => by subst e; linarith)
    have hmin_x : IsLocalMin f x₀ :=
      Filter.eventually_of_mem (Icc_mem_nhds hx₀_gt hx₀_lt) fun y hy => hx₀_min hy
    have heven : ∀ t : ℝ, f (-t) = f t := fun t => by simp [f, Real.cos_neg]
    have hmin_neg : IsLocalMin f (-x₀) := by
      have hmem : Set.Icc (-3 * Real.pi) (-Real.pi) ∈ nhds (-x₀) :=
        Icc_mem_nhds (by linarith) (by linarith)
      refine Filter.eventually_of_mem hmem fun y hy => ?_
      rw [← heven y, heven x₀]
      exact hx₀_min ⟨by linarith [hy.2], by linarith [hy.1]⟩
    exact ⟨x₀, -x₀, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
      by linarith [Real.pi_pos], hmin_x, hmin_neg⟩
  · refine ⟨2, fun x => ?_⟩
    rw [deriv_f_eq, Real.norm_eq_abs]
    have h1 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    have h2 : |x / (1 + x ^ 2) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + x ^ 2) ^ 2)]
      rw [div_le_one (by positivity)]
      have : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
      nlinarith [sq_nonneg x]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [deriv_f_eq]
    refine ⟨4, lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDeriv_df x).differentiableAt) fun x => ?_⟩
    rw [(hasDeriv_df x).deriv]
    show ‖ddf x‖₊ ≤ (4 : NNReal)
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    push_cast
    unfold ddf
    have h1 : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
    have h2 : |(1 - 3 * x ^ 2) / (1 + x ^ 2) ^ 3| ≤ 3 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + x ^ 2) ^ 3)]
      rw [div_le_iff₀ (by positivity)]
      have hnum : |1 - 3 * x ^ 2| ≤ 3 * (1 + x ^ 2) := abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩
      have hden : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 3 := by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
      linarith
    exact (abs_add_le _ _).trans (by linarith)

end OMA.P_mo_315834

theorem OMA.solution : type_of% @OMA.S_mo_315834.main :=
  OMA.P_mo_315834.proof
