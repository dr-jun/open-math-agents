import OMAStatements.S_mo_193429_c2

namespace OMA.P_mo_193429_c2

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Real Topology

private def clamp1 : BoundedContinuousFunction ℝ ℝ where
  toFun x := max (-1) (min 1 x)
  continuous_toFun := by fun_prop
  map_bounded' := ⟨2, fun x y => by
    have hx1 : -1 ≤ max (-1) (min 1 x) := le_max_left _ _
    have hx2 : max (-1) (min 1 x) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have hy1 : -1 ≤ max (-1) (min 1 y) := le_max_left _ _
    have hy2 : max (-1) (min 1 y) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    rw [Real.dist_eq]
    exact abs_le.2 ⟨by linarith, by linarith⟩⟩

private def clamp2 : BoundedContinuousFunction ℝ ℝ where
  toFun x := (clamp1 x) ^ 2
  continuous_toFun := clamp1.continuous.pow 2
  map_bounded' := ⟨1, fun x y => by
    have hbd (z : ℝ) : 0 ≤ (clamp1 z) ^ 2 ∧ (clamp1 z) ^ 2 ≤ 1 := by
      refine ⟨sq_nonneg _, ?_⟩
      have h1 : -1 ≤ clamp1 z := le_max_left _ _
      have h2 : clamp1 z ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      nlinarith
    have hx := hbd x
    have hy := hbd y
    rw [Real.dist_eq]
    exact abs_le.2 ⟨by linarith, by linarith⟩⟩

private def distIcc : BoundedContinuousFunction ℝ ℝ where
  toFun x := min 1 |x - clamp1 x|
  continuous_toFun := by
    refine continuous_const.min (continuous_id.sub clamp1.continuous).abs
  map_bounded' := ⟨1, fun x y => by
    have hx1 : 0 ≤ min 1 |x - clamp1 x| := le_min (by norm_num) (abs_nonneg _)
    have hx2 : min 1 |x - clamp1 x| ≤ 1 := min_le_left _ _
    have hy1 : 0 ≤ min 1 |y - clamp1 y| := le_min (by norm_num) (abs_nonneg _)
    have hy2 : min 1 |y - clamp1 y| ≤ 1 := min_le_left _ _
    rw [Real.dist_eq]
    exact abs_le.2 ⟨by linarith, by linarith⟩⟩

private lemma clamp1_eq_self {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : clamp1 x = x := by
  change max (-1) (min 1 x) = x
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma distIcc_eq_zero_iff (x : ℝ) : distIcc x = 0 ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
  change min 1 |x - clamp1 x| = 0 ↔ _
  constructor
  · intro h
    have h0 : |x - clamp1 x| = 0 := by
      rcases min_eq_iff.1 h with ⟨h1, _⟩ | ⟨h2, _⟩
      · norm_num at h1
      · exact h2
    have hx : x = clamp1 x := sub_eq_zero.1 (abs_eq_zero.1 h0)
    rw [hx]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · intro hx
    rw [clamp1_eq_self hx, sub_self, abs_zero, min_eq_right (by norm_num)]

private lemma integral_sub_mean_sq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Ω → ℝ) (hW : Integrable W P)
    (hW2 : Integrable (fun ω => (W ω) ^ 2) P) :
    ∫ ω, (W ω - ∫ ω', W ω' ∂P) ^ 2 ∂P = (∫ ω, (W ω) ^ 2 ∂P) - (∫ ω, W ω ∂P) ^ 2 := by
  set μ := ∫ ω', W ω' ∂P
  have h1 : (fun ω => (W ω - μ) ^ 2) = fun ω => (W ω) ^ 2 - (2 * μ) * W ω + μ ^ 2 := by
    ext ω; ring
  have h2m : Integrable (fun ω => (2 * μ) * W ω) P := hW.const_mul (2 * μ)
  have hsub : Integrable (fun ω => (W ω) ^ 2 - (2 * μ) * W ω) P := hW2.sub h2m
  have hadd_eq : ∫ ω, ((W ω) ^ 2 - (2 * μ) * W ω + μ ^ 2) ∂P =
      (∫ ω, ((W ω) ^ 2 - (2 * μ) * W ω) ∂P) + ∫ _ : Ω, μ ^ 2 ∂P :=
    integral_add hsub (integrable_const (μ ^ 2))
  have hsub_eq : ∫ ω, ((W ω) ^ 2 - (2 * μ) * W ω) ∂P =
      (∫ ω, (W ω) ^ 2 ∂P) - ∫ ω, (2 * μ) * W ω ∂P :=
    integral_sub hW2 h2m
  rw [h1, hadd_eq, hsub_eq, integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, μ]
  ring

private lemma norm_charFun_sq_le {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Ω → ℝ) (hWm : Measurable W)
    (hWbd : ∀ ω, W ω ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    let μ := ∫ ω, W ω ∂P
    let v := ∫ ω, (W ω - μ) ^ 2 ∂P
    ‖charFun (P.map W) t‖ ^ 2 ≤ Real.exp (-(2 / Real.pi ^ 2 * t ^ 2 * v) + 2 * t ^ 6) := by
  intro μ v
  have hWint : Integrable W P :=
    Integrable.of_bound hWm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact abs_le.2 (hWbd ω))
  have hW2int : Integrable (fun ω => (W ω) ^ 2) P :=
    Integrable.of_bound (hWm.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [(hWbd ω).1, (hWbd ω).2])
  have hμ_bd : μ ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · calc (-1 : ℝ) = ∫ _ : Ω, (-1 : ℝ) ∂P := by simp
        _ ≤ ∫ ω, W ω ∂P := integral_mono (integrable_const _) hWint fun ω => (hWbd ω).1
    · calc ∫ ω, W ω ∂P ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
            integral_mono hWint (integrable_const _) fun ω => (hWbd ω).2
        _ = 1 := by simp
  have hdiff_bd : ∀ ω, |W ω - μ| ≤ 2 := fun ω =>
    abs_le.2 ⟨by linarith [(hWbd ω).1, hμ_bd.2], by linarith [(hWbd ω).2, hμ_bd.1]⟩
  have hu_bd : ∀ ω, |t * (W ω - μ)| ≤ 1 := fun ω => by
    rw [abs_mul, abs_of_nonneg ht0]
    nlinarith [hdiff_bd ω]
  have hu_pi : ∀ ω, |t * (W ω - μ)| ≤ Real.pi := fun ω =>
    (hu_bd ω).trans (by linarith [Real.two_le_pi])
  have hv_nonneg : 0 ≤ v := integral_nonneg fun ω => sq_nonneg _
  have hv_le_one : v ≤ 1 := by
    have hv_eq : v = (∫ ω, (W ω) ^ 2 ∂P) - μ ^ 2 := integral_sub_mean_sq P W hWint hW2int
    rw [hv_eq]
    have hW2_le : ∫ ω, (W ω) ^ 2 ∂P ≤ 1 := by
      calc ∫ ω, (W ω) ^ 2 ∂P ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
            integral_mono hW2int (integrable_const _) fun ω => by
              nlinarith [(hWbd ω).1, (hWbd ω).2]
        _ = 1 := by simp
    nlinarith [sq_nonneg μ]
  have hshift : charFun (P.map W) t =
      Complex.exp ((t * μ : ℝ) * I) * ∫ ω, Complex.exp ((t * (W ω - μ) : ℝ) * I) ∂P := by
    rw [charFun_apply_real, integral_map hWm.aemeasurable (by fun_prop)]
    rw [← integral_const_mul]
    congr 1; ext ω
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  set Z : ℂ := ∫ ω, Complex.exp ((t * (W ω - μ) : ℝ) * I) ∂P
  have hnorm_eq : ‖charFun (P.map W) t‖ = ‖Z‖ := by
    rw [hshift, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hZint : Integrable (fun ω => Complex.exp ((t * (W ω - μ) : ℝ) * I)) P :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => by
      rw [Complex.norm_exp_ofReal_mul_I])
  have hZre : Z.re = ∫ ω, Real.cos (t * (W ω - μ)) ∂P := by
    have h := (Complex.reCLM.integral_comp_comm hZint).symm
    change Z.re = ∫ ω, (Complex.exp ((t * (W ω - μ) : ℝ) * I)).re ∂P at h
    exact h.trans (integral_congr_ae (ae_of_all _ fun ω => Complex.exp_ofReal_mul_I_re _))
  have hZim : Z.im = ∫ ω, Real.sin (t * (W ω - μ)) ∂P := by
    have h := (Complex.imCLM.integral_comp_comm hZint).symm
    change Z.im = ∫ ω, (Complex.exp ((t * (W ω - μ) : ℝ) * I)).im ∂P at h
    exact h.trans (integral_congr_ae (ae_of_all _ fun ω => Complex.exp_ofReal_mul_I_im _))
  have hcos_int : Integrable (fun ω => Real.cos (t * (W ω - μ))) P :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun ω => Real.sin (t * (W ω - μ))) P :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => by
      simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
  have hsq_int : Integrable (fun ω => (W ω - μ) ^ 2) P :=
    Integrable.of_bound ((hWm.sub measurable_const).pow_const 2).aestronglyMeasurable 4
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_abs (W ω - μ), hdiff_bd ω, abs_nonneg (W ω - μ)])
  set c : ℝ := 2 / Real.pi ^ 2
  have hc_pos : 0 < c := by positivity
  have hc_le_one : c ≤ 1 := by
    dsimp [c]
    rw [div_le_one (by positivity)]
    nlinarith [Real.two_le_pi]
  have hre_nonneg : 0 ≤ Z.re := by
    rw [hZre]
    refine integral_nonneg fun ω => ?_
    change (0 : ℝ) ≤ Real.cos (t * (W ω - μ))
    have h1 := Real.one_sub_sq_div_two_le_cos (x := t * (W ω - μ))
    have h2 : (t * (W ω - μ)) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (t * (W ω - μ)), hu_bd ω, abs_nonneg (t * (W ω - μ))]
    linarith
  have hre_le : Z.re ≤ 1 - c * t ^ 2 * v := by
    rw [hZre]
    have hrhs_int : Integrable (fun ω => 1 - c * t ^ 2 * (W ω - μ) ^ 2) P :=
      (integrable_const (1 : ℝ)).sub (hsq_int.const_mul (c * t ^ 2))
    calc ∫ ω, Real.cos (t * (W ω - μ)) ∂P
        ≤ ∫ ω, (1 - c * t ^ 2 * (W ω - μ) ^ 2) ∂P :=
          integral_mono hcos_int hrhs_int fun ω => by
            have := Real.cos_le_one_sub_mul_cos_sq (hu_pi ω)
            nlinarith
      _ = 1 - c * t ^ 2 * v := by
          rw [integral_sub (integrable_const (1 : ℝ)) (hsq_int.const_mul (c * t ^ 2)),
            integral_const_mul]
          simp [v]
  have hre_sq : Z.re ^ 2 ≤ 1 - c * t ^ 2 * v := by
    have hctv_nn : 0 ≤ c * t ^ 2 * v := by positivity
    have hctv_le : c * t ^ 2 * v ≤ 1 := by nlinarith
    nlinarith
  have him_abs : |Z.im| ≤ (4 / 3 : ℝ) * t ^ 3 := by
    rw [hZim]
    have hlin_int : Integrable (fun ω => t * (W ω - μ)) P :=
      (hWint.sub (integrable_const μ)).const_mul t
    have hmean0 : ∫ ω, t * (W ω - μ) ∂P = 0 := by
      rw [integral_const_mul, integral_sub hWint (integrable_const μ)]
      simp [μ]
    have hsub_eq : ∫ ω, Real.sin (t * (W ω - μ)) ∂P =
        ∫ ω, (Real.sin (t * (W ω - μ)) - t * (W ω - μ)) ∂P := by
      have h := integral_sub hsin_int hlin_int
      linarith
    rw [hsub_eq]
    calc |∫ ω, (Real.sin (t * (W ω - μ)) - t * (W ω - μ)) ∂P|
        ≤ ∫ ω, |Real.sin (t * (W ω - μ)) - t * (W ω - μ)| ∂P := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun ω => Real.sin (t * (W ω - μ)) - t * (W ω - μ))
      _ ≤ ∫ _ : Ω, ((4 / 3 : ℝ) * t ^ 3) ∂P :=
          integral_mono (hsin_int.sub hlin_int).abs (integrable_const _) fun ω => by
            have h1 := Real.abs_sub_sin_le (t * (W ω - μ))
            rw [abs_sub_comm] at h1
            have h2 : |t * (W ω - μ)| ≤ 2 * t := by
              rw [abs_mul, abs_of_nonneg ht0]
              nlinarith [hdiff_bd ω]
            have h3 : |t * (W ω - μ)| ^ 3 ≤ (2 * t) ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _) h2 3
            linarith
      _ = (4 / 3 : ℝ) * t ^ 3 := by simp
  have him_sq : Z.im ^ 2 ≤ 2 * t ^ 6 := by
    have h1 : Z.im ^ 2 ≤ ((4 / 3 : ℝ) * t ^ 3) ^ 2 := by
      nlinarith [sq_abs Z.im, him_abs, abs_nonneg Z.im, pow_nonneg ht0 3]
    nlinarith [pow_nonneg ht0 6]
  have hnorm_sq : ‖Z‖ ^ 2 = Z.re ^ 2 + Z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  calc ‖charFun (P.map W) t‖ ^ 2 = Z.re ^ 2 + Z.im ^ 2 := by rw [hnorm_eq, hnorm_sq]
    _ ≤ (-(c * t ^ 2 * v) + 2 * t ^ 6) + 1 := by linarith
    _ ≤ Real.exp (-(c * t ^ 2 * v) + 2 * t ^ 6) := Real.add_one_le_exp _

private lemma variance_eventually_ge {Ω Ω₁ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    (P : Measure Ω) [IsProbabilityMeasure P] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    (X : ℕ → Ω → ℝ) (hXm : ∀ n, Measurable (X n)) (hXbd : ∀ n ω, X n ω ∈ Set.Icc (-1 : ℝ) 1)
    (Y : Ω₁ → ℝ) (hY : TendstoInDistribution X atTop Y (fun _ => P) P₁)
    (hYnd : ∀ c : ℝ, P₁.map Y ≠ Measure.dirac c) :
    ∃ (v : ℝ) (N₀ : ℕ), 0 < v ∧
      ∀ n ≥ N₀, v / 2 ≤ ∫ ω, (X n ω - ∫ ω', X n ω' ∂P) ^ 2 ∂P := by
  have htend (f : BoundedContinuousFunction ℝ ℝ) :
      Tendsto (fun n => ∫ x, f x ∂(P.map (X n))) atTop (𝓝 (∫ x, f x ∂(P₁.map Y))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hY.tendsto) f
  have hdist0 : ∫ x, distIcc x ∂(P₁.map Y) = 0 := by
    have h := htend distIcc
    have hconst : (fun n => ∫ x, distIcc x ∂(P.map (X n))) = fun _ => 0 := by
      ext n
      rw [integral_map (hXm n).aemeasurable distIcc.continuous.aestronglyMeasurable]
      simp [fun ω => (distIcc_eq_zero_iff (X n ω)).2 (hXbd n ω)]
    rw [hconst] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hY_ae_Icc : ∀ᵐ ω ∂P₁, Y ω ∈ Set.Icc (-1 : ℝ) 1 := by
    have hdist_int : Integrable (fun x => distIcc x) (P₁.map Y) :=
      distIcc.integrable (μ := P₁.map Y)
    have hae_map : (fun x => distIcc x) =ᵐ[P₁.map Y] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => le_min (by norm_num) (abs_nonneg _)) hdist_int).1
        hdist0
    have hae : (fun ω => distIcc (Y ω)) =ᵐ[P₁] 0 :=
      ae_of_ae_map hY.aemeasurable_limit hae_map
    filter_upwards [hae] with ω hω
    exact (distIcc_eq_zero_iff (Y ω)).1 hω
  have hYint : Integrable Y P₁ :=
    Integrable.of_bound hY.aemeasurable_limit.aestronglyMeasurable 1 (by
      filter_upwards [hY_ae_Icc] with ω hω
      rw [Real.norm_eq_abs]; exact abs_le.2 hω)
  have hY2int : Integrable (fun ω => (Y ω) ^ 2) P₁ :=
    Integrable.of_bound (hY.aemeasurable_limit.pow_const 2).aestronglyMeasurable 1 (by
      filter_upwards [hY_ae_Icc] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [hω.1, hω.2])
  set μ := ∫ ω, Y ω ∂P₁
  set m₂ := ∫ ω, (Y ω) ^ 2 ∂P₁
  have hμ_tend : Tendsto (fun n => ∫ ω, X n ω ∂P) atTop (𝓝 μ) := by
    have h := htend clamp1
    have h1 : (fun n => ∫ x, clamp1 x ∂(P.map (X n))) = fun n => ∫ ω, X n ω ∂P := by
      ext n
      rw [integral_map (hXm n).aemeasurable clamp1.continuous.aestronglyMeasurable]
      congr 1; ext ω; exact clamp1_eq_self (hXbd n ω)
    have h2 : ∫ x, clamp1 x ∂(P₁.map Y) = μ := by
      rw [integral_map hY.aemeasurable_limit clamp1.continuous.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hY_ae_Icc] with ω hω
      exact clamp1_eq_self hω
    rwa [h1, h2] at h
  have hm2_tend : Tendsto (fun n => ∫ ω, (X n ω) ^ 2 ∂P) atTop (𝓝 m₂) := by
    have h := htend clamp2
    have h1 : (fun n => ∫ x, clamp2 x ∂(P.map (X n))) = fun n => ∫ ω, (X n ω) ^ 2 ∂P := by
      ext n
      rw [integral_map (hXm n).aemeasurable clamp2.continuous.aestronglyMeasurable]
      congr 1; ext ω; change (clamp1 (X n ω)) ^ 2 = (X n ω) ^ 2; rw [clamp1_eq_self (hXbd n ω)]
    have h2 : ∫ x, clamp2 x ∂(P₁.map Y) = m₂ := by
      rw [integral_map hY.aemeasurable_limit clamp2.continuous.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hY_ae_Icc] with ω hω
      change (clamp1 (Y ω)) ^ 2 = (Y ω) ^ 2; rw [clamp1_eq_self hω]
    rwa [h1, h2] at h
  set v := m₂ - μ ^ 2
  have hv_eq : v = ∫ ω, (Y ω - μ) ^ 2 ∂P₁ :=
    (integral_sub_mean_sq P₁ Y hYint hY2int).symm
  have hv_pos : 0 < v := by
    have hv_nn : 0 ≤ v := hv_eq ▸ integral_nonneg fun ω => sq_nonneg _
    refine lt_of_le_of_ne hv_nn fun hv0 => ?_
    have hsq_int : Integrable (fun ω => (Y ω - μ) ^ 2) P₁ := by
      have h1 : (fun ω => (Y ω - μ) ^ 2) = fun ω => (Y ω) ^ 2 - (2 * μ) * Y ω + μ ^ 2 := by
        ext ω; ring
      rw [h1]
      exact (hY2int.sub (hYint.const_mul _)).add (integrable_const _)
    have hae0 : (fun ω => (Y ω - μ) ^ 2) =ᵐ[P₁] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hsq_int).1 (hv_eq.symm.trans hv0.symm)
    have hYeq : Y =ᵐ[P₁] fun _ => μ := by
      filter_upwards [hae0] with ω hω
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 hω)
    apply hYnd μ
    rw [Measure.map_congr hYeq, Measure.map_const, measure_univ, one_smul]
  have hvar_eq (n : ℕ) :
      ∫ ω, (X n ω - ∫ ω', X n ω' ∂P) ^ 2 ∂P =
        (∫ ω, (X n ω) ^ 2 ∂P) - (∫ ω, X n ω ∂P) ^ 2 := by
    have hXint : Integrable (X n) P :=
      Integrable.of_bound (hXm n).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact abs_le.2 (hXbd n ω))
    have hX2int : Integrable (fun ω => (X n ω) ^ 2) P :=
      Integrable.of_bound ((hXm n).pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [(hXbd n ω).1, (hXbd n ω).2])
    exact integral_sub_mean_sq P (X n) hXint hX2int
  have hvar_tend :
      Tendsto (fun n => ∫ ω, (X n ω - ∫ ω', X n ω' ∂P) ^ 2 ∂P) atTop (𝓝 v) := by
    simp_rw [hvar_eq]
    exact hm2_tend.sub (hμ_tend.pow 2)
  have hev : ∀ᶠ n in atTop, v / 2 ≤ ∫ ω, (X n ω - ∫ ω', X n ω' ∂P) ^ 2 ∂P :=
    hvar_tend.eventually (Ici_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  exact ⟨v, N₀, hv_pos, hN₀⟩

private lemma main_proof (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
    (hP : IsProbabilityMeasure P) (X : ℕ → Ω → ℝ)
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hXbd : ∀ n ω, X n ω ∈ Set.Icc (-1 : ℝ) 1)
    (h3 : ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (_ : IsProbabilityMeasure P₁)
      (Y : Ω₁ → ℝ), TendstoInDistribution X atTop Y (fun _ => P) P₁ ∧
        ∀ c : ℝ, P₁.map Y ≠ Measure.dirac c)
    (p : ℝ) (hp : 1 / 2 < p)
    (h2 : ∃ (Ω₂ : Type) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₂)
      (Z : Ω₂ → ℝ),
      TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) ^ p * OMA.S_mo_193429_c2.avg X n ω) atTop Z
        (fun _ => P) P₂) : False := by
  let := mΩ
  have := hP
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, Y, hY, hYnd⟩ := h3
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, Z, hZ⟩ := h2
  let := mΩ₁
  let := mΩ₂
  have := hP₁
  have := hP₂
  let q : ℝ := (1 / 2 + min p 1) / 2
  have hq_gt : 1 / 2 < q := by dsimp [q]; linarith [lt_min hp (by norm_num : (1 / 2 : ℝ) < 1)]
  have hq_lt_p : q < p := by
    dsimp [q]; linarith [min_le_left p 1, lt_min hp (by norm_num : (1 / 2 : ℝ) < 1)]
  have hq_lt_1 : q < 1 := by
    dsimp [q]; linarith [min_le_right p 1, lt_min hp (by norm_num : (1 / 2 : ℝ) < 1)]
  let θ : ℕ → ℝ := fun n => (n : ℝ) ^ (q - 1)
  have hθ_tend : Tendsto θ atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < -(q - 1))).comp tendsto_natCast_atTop_atTop
    refine h.congr fun n => ?_
    change ((n : ℝ) ^ (-( -(q - 1)))) = (n : ℝ) ^ (q - 1)
    ring_nf
  have hscale_in_meas :
      TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (n : ℝ) ^ (q - p)) atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (q - p)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by linarith : 0 < -(q - p))).comp
        tendsto_natCast_atTop_atTop
      refine h.congr fun n => ?_
      change ((n : ℝ) ^ (-( -(q - p)))) = (n : ℝ) ^ (q - p)
      ring_nf
    have hev : ∀ᶠ n : ℕ in atTop, |(n : ℝ) ^ (q - p)| < ε := by
      filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hε)] with n hn
      simpa [Metric.mem_ball, Real.dist_eq] using hn
    refine (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [hev] with n hn
    change P {x : Ω | ε ≤ ‖(n : ℝ) ^ (q - p) - 0‖} = 0
    have hempty : {x : Ω | ε ≤ ‖(n : ℝ) ^ (q - p) - 0‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, Set.mem_empty_iff_false, iff_false,
        not_le]
      exact hn
    rw [hempty, measure_empty]
  have hZq : TendstoInDistribution
      (fun (n : ℕ) ω => ((n : ℝ) ^ p * OMA.S_mo_193429_c2.avg X n ω) * (n : ℝ) ^ (q - p))
      atTop (fun ω => Z ω * (0 : ℝ)) (fun _ => P) P₂ :=
    hZ.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun xy : ℝ × ℝ => xy.1 * xy.2) (by fun_prop) hscale_in_meas
      (fun _ => measurable_const.aemeasurable)
  have hcf_tend :
      Tendsto (fun n : ℕ =>
        ‖charFun (P.map (fun ω =>
          ((n : ℝ) ^ p * OMA.S_mo_193429_c2.avg X n ω) * (n : ℝ) ^ (q - p))) 1‖)
        atTop (𝓝 1) := by
    have h := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hZq.tendsto) 1
    change Tendsto (fun n : ℕ =>
      charFun (P.map (fun ω =>
        ((n : ℝ) ^ p * OMA.S_mo_193429_c2.avg X n ω) * (n : ℝ) ^ (q - p))) 1)
      atTop (𝓝 (charFun (P₂.map (fun ω => Z ω * (0 : ℝ))) 1)) at h
    have hlim : charFun (P₂.map (fun ω => Z ω * (0 : ℝ))) 1 = 1 := by
      simp [Measure.map_const, charFun_dirac]
    rw [hlim] at h
    simpa using h.norm
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      (1 / 4 : ℝ) < ‖charFun (P.map (fun ω => (n : ℝ) ^ q * OMA.S_mo_193429_c2.avg X n ω)) 1‖ ^ 2 := by
    have h1 : ∀ᶠ n : ℕ in atTop,
        (1 / 2 : ℝ) < ‖charFun (P.map (fun ω =>
          ((n : ℝ) ^ p * OMA.S_mo_193429_c2.avg X n ω) * (n : ℝ) ^ (q - p))) 1‖ :=
      hcf_tend.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [h1, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hfun : (fun ω => ((n : ℝ) ^ p * OMA.S_mo_193429_c2.avg X n ω) * (n : ℝ) ^ (q - p)) =
        fun ω => (n : ℝ) ^ q * OMA.S_mo_193429_c2.avg X n ω := by
      ext ω
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
      calc ((n : ℝ) ^ p * OMA.S_mo_193429_c2.avg X n ω) * (n : ℝ) ^ (q - p)
          = ((n : ℝ) ^ p * (n : ℝ) ^ (q - p)) * OMA.S_mo_193429_c2.avg X n ω := by ring
        _ = (n : ℝ) ^ (p + (q - p)) * OMA.S_mo_193429_c2.avg X n ω := by
            rw [← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ q * OMA.S_mo_193429_c2.avg X n ω := by ring_nf
    rw [hfun] at hn
    nlinarith
  obtain ⟨v, N₀, hv_pos, hvar_ge⟩ := variance_eventually_ge P P₁ X hXm hXbd Y hY hYnd
  let c : ℝ := 2 / Real.pi ^ 2
  have hc_pos : 0 < c := by positivity
  have hev_θ_half : ∀ᶠ n : ℕ in atTop, θ n ≤ 1 / 2 :=
    hθ_tend.eventually (Iic_mem_nhds (by norm_num))
  have hev_θ_small : ∀ᶠ n : ℕ in atTop, 2 * (θ n) ^ 4 ≤ c * v / 4 := by
    have ht : Tendsto (fun n : ℕ => 2 * (θ n) ^ 4) atTop (𝓝 0) := by
      simpa using (hθ_tend.pow 4).const_mul 2
    exact ht.eventually (Iic_mem_nhds (by positivity))
  have hev_pow_big : ∀ᶠ n : ℕ in atTop, 16 / (c * v) ≤ (n : ℝ) ^ (2 * q - 1) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * q - 1)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 2 * q - 1)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (Ici_mem_atTop _)
  obtain ⟨n, hlb, hn1, hn2N, hθ_half, hθ_small, hpow_big⟩ :=
    (hev_lb.and <| (eventually_ge_atTop (1 : ℕ)).and <| (eventually_ge_atTop (2 * N₀)).and <|
      hev_θ_half.and <| hev_θ_small.and hev_pow_big).exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hθ_nn : 0 ≤ θ n := Real.rpow_nonneg hn_pos.le _
  have havg_eq : (fun ω => (n : ℝ) ^ q * OMA.S_mo_193429_c2.avg X n ω) =
      fun ω => θ n * ∑ i ∈ Finset.range n, X i ω := by
    ext ω
    unfold OMA.S_mo_193429_c2.avg
    have hpow : (n : ℝ) ^ q / (n : ℝ) = θ n := by
      dsimp [θ]
      rw [← Real.rpow_sub_one hn_pos.ne']
    calc (n : ℝ) ^ q * ((∑ i ∈ Finset.range n, X i ω) / n)
        = ((n : ℝ) ^ q / n) * ∑ i ∈ Finset.range n, X i ω := by ring
      _ = θ n * ∑ i ∈ Finset.range n, X i ω := by rw [hpow]
  have hcf_prod : charFun (P.map (fun ω => (n : ℝ) ^ q * OMA.S_mo_193429_c2.avg X n ω)) 1 =
      ∏ i ∈ Finset.range n, charFun (P.map (X i)) (θ n) := by
    rw [havg_eq, charFun_map_mul_comp
      (Finset.aemeasurable_fun_sum _ fun i _ => (hXm i).aemeasurable), mul_one]
    have := (hindep.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
      (fun i _ => (hXm i).aemeasurable)
    simpa [Finset.prod_apply] using congrFun this (θ n)
  have hprod_sq :
      ‖charFun (P.map (fun ω => (n : ℝ) ^ q * OMA.S_mo_193429_c2.avg X n ω)) 1‖ ^ 2 ≤
        Real.exp (-((n - N₀ : ℕ) : ℝ) * (c * (v / 2) * (θ n) ^ 2 - 2 * (θ n) ^ 6)) := by
    rw [hcf_prod, norm_prod, ← Finset.prod_pow]
    have hsplit : Finset.range n = Finset.range N₀ ∪ Finset.Ico N₀ n := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range N₀) (Finset.Ico N₀ n) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hhead : ∏ i ∈ Finset.range N₀, ‖charFun (P.map (X i)) (θ n)‖ ^ 2 ≤ 1 := by
      refine Finset.prod_le_one (fun i _ => sq_nonneg _) fun i _ => ?_
      have : IsProbabilityMeasure (P.map (X i)) :=
        Measure.isProbabilityMeasure_map (hXm i).aemeasurable
      have := norm_charFun_le_one (μ := P.map (X i)) (θ n)
      nlinarith [norm_nonneg (charFun (P.map (X i)) (θ n))]
    have htail : ∏ i ∈ Finset.Ico N₀ n, ‖charFun (P.map (X i)) (θ n)‖ ^ 2 ≤
        ∏ _i ∈ Finset.Ico N₀ n, Real.exp (-(c * (v / 2) * (θ n) ^ 2) + 2 * (θ n) ^ 6) := by
      refine Finset.prod_le_prod (fun i _ => sq_nonneg _) fun i hi => ?_
      have hiN : N₀ ≤ i := (Finset.mem_Ico.1 hi).1
      have h1 := norm_charFun_sq_le P (X i) (hXm i) (hXbd i) hθ_nn hθ_half
      refine h1.trans (Real.exp_le_exp.2 ?_)
      have hv := hvar_ge i hiN
      have hmul : 2 / Real.pi ^ 2 * (θ n) ^ 2 * (v / 2) ≤
          2 / Real.pi ^ 2 * (θ n) ^ 2 * ∫ ω, (X i ω - ∫ ω', X i ω' ∂P) ^ 2 ∂P :=
        mul_le_mul_of_nonneg_left hv (by positivity)
      dsimp only [c]
      linarith
    calc (∏ i ∈ Finset.range N₀, ‖charFun (P.map (X i)) (θ n)‖ ^ 2) *
          (∏ i ∈ Finset.Ico N₀ n, ‖charFun (P.map (X i)) (θ n)‖ ^ 2)
        ≤ 1 * ∏ _i ∈ Finset.Ico N₀ n, Real.exp (-(c * (v / 2) * (θ n) ^ 2) + 2 * (θ n) ^ 6) :=
          mul_le_mul hhead htail (Finset.prod_nonneg fun _ _ => sq_nonneg _) zero_le_one
      _ = Real.exp (-((n - N₀ : ℕ) : ℝ) * (c * (v / 2) * (θ n) ^ 2 - 2 * (θ n) ^ 6)) := by
          rw [one_mul, Finset.prod_const, Nat.card_Ico, ← Real.exp_nat_mul]
          congr 1; ring
  have hexp_le : -((n - N₀ : ℕ) : ℝ) * (c * (v / 2) * (θ n) ^ 2 - 2 * (θ n) ^ 6) ≤ -2 := by
    have hsub_ge : (n : ℝ) / 2 ≤ ((n - N₀ : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 2 * ((n - N₀ : ℕ) : ℝ) := by
        norm_cast; omega
      linarith
    have hterm_ge : c * v / 4 * (θ n) ^ 2 ≤ c * (v / 2) * (θ n) ^ 2 - 2 * (θ n) ^ 6 := by
      have : 2 * (θ n) ^ 6 = (2 * (θ n) ^ 4) * (θ n) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg (θ n)]
    have hθsq_mul : (n : ℝ) * (θ n) ^ 2 = (n : ℝ) ^ (2 * q - 1) := by
      dsimp [θ]
      calc (n : ℝ) * ((n : ℝ) ^ (q - 1)) ^ 2
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((q - 1) * 2) := by
              rw [Real.rpow_one, ← Real.rpow_mul_natCast hn_pos.le]; norm_cast
        _ = (n : ℝ) ^ (1 + (q - 1) * 2) := by rw [← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (2 * q - 1) := by ring_nf
    have hprod_ge : 2 ≤ ((n - N₀ : ℕ) : ℝ) * (c * (v / 2) * (θ n) ^ 2 - 2 * (θ n) ^ 6) := by
      calc (2 : ℝ) = c * v / 8 * (16 / (c * v)) := by field_simp; ring
        _ ≤ c * v / 8 * (n : ℝ) ^ (2 * q - 1) :=
            mul_le_mul_of_nonneg_left hpow_big (by positivity)
        _ = (n : ℝ) / 2 * (c * v / 4 * (θ n) ^ 2) := by
            rw [← hθsq_mul]; ring
        _ ≤ ((n - N₀ : ℕ) : ℝ) * (c * (v / 2) * (θ n) ^ 2 - 2 * (θ n) ^ 6) :=
            mul_le_mul hsub_ge hterm_ge (by positivity) (by positivity)
    linarith
  have he2 : Real.exp (-2) ≤ (1 / 4 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (Real.exp_pos 2) (by norm_num)]
    have h1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  linarith [hprod_sq.trans (Real.exp_le_exp.2 hexp_le)]

end OMA.P_mo_193429_c2

theorem OMA.solution : type_of% @OMA.S_mo_193429_c2.main := by
  intro Ω mΩ P hP X hXm hindep hXbd _havg h3 p hp h2
  exact OMA.P_mo_193429_c2.main_proof Ω mΩ P hP X hXm hindep hXbd h3 p hp h2
