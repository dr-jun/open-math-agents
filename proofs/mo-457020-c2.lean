import OMAStatements.S_mo_457020_c2

open MeasureTheory Metric Set
open scoped Distributions ContDiff

namespace OMA.P_mo_457020_c2

open OMA.S_mo_457020_c2

private noncomputable def e₀ : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private noncomputable def e₁ : Plane := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]
private lemma norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]

private lemma norm_sq_eq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_e₀ (x : Plane) : inner ℝ x e₀ = x 0 := by
  simp [e₀, EuclideanSpace.inner_single_right]

private lemma inner_e₁ (x : Plane) : inner ℝ x e₁ = x 1 := by
  simp [e₁, EuclideanSpace.inner_single_right]

private lemma norm_coord_complex (x : Plane) : ‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖ = ‖x‖ := by
  have h1 : 0 ≤ ‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [sq_abs ‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖, sq_abs ‖x‖,
    show ‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖ ^ 2 = ‖x‖ ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, norm_sq_eq]
      simp [Complex.normSq_apply, sq]]

private noncomputable def phi (x : Plane) : ℝ := Real.exp (1 / ‖x‖ ^ 2)

private noncomputable def fSmooth (x : Plane) : ℂ :=
  Complex.exp (Complex.I * (phi x : ℂ))

private noncomputable def f (x : Plane) : ℂ :=
  if x = 0 then 0 else fSmooth x

private noncomputable def g (x : Plane) : ℂ :=
  Complex.I * Complex.exp (Complex.I * (phi x : ℂ)) * (phi x : ℂ) *
    ((-2 / ‖x‖ ^ 4 : ℝ) : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))

private lemma phi_pos (x : Plane) : 0 < phi x := Real.exp_pos _

private lemma norm_fSmooth (x : Plane) : ‖fSmooth x‖ = 1 := by
  rw [fSmooth, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_f_le_one (x : Plane) : ‖f x‖ ≤ 1 := by
  unfold f
  split_ifs
  · simp
  · rw [norm_fSmooth]

private lemma measurable_f : Measurable f := by
  unfold f
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  unfold fSmooth phi
  fun_prop

private lemma locallyIntegrableOn_f : LocallyIntegrableOn f (disc : Set Plane) volume := by
  have hint : IntegrableOn f (ball (0 : Plane) 1) volume :=
    IntegrableOn.of_bound measure_ball_lt_top measurable_f.aestronglyMeasurable 1
      (Filter.Eventually.of_forall norm_f_le_one)
  exact hint.locallyIntegrableOn

private lemma contDiff_norm_sq : ContDiff ℝ ∞ (fun x : Plane => ‖x‖ ^ 2) := by
  have h : (fun x : Plane => ‖x‖ ^ 2) = fun x : Plane =>
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) ^ 2 +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) ^ 2 := by
    ext x
    exact norm_sq_eq x
  rw [h]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)

private lemma contDiffOn_phi : ContDiffOn ℝ ∞ phi {0}ᶜ := by
  have hne : ∀ x ∈ ({0}ᶜ : Set Plane), ‖x‖ ^ 2 ≠ 0 := fun x hx =>
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h1 : ContDiffOn ℝ ∞ (fun x : Plane => (‖x‖ ^ 2)⁻¹) {0}ᶜ :=
    contDiff_norm_sq.contDiffOn.inv hne
  have heq : phi = fun x : Plane => Real.exp (‖x‖ ^ 2)⁻¹ := by
    ext x; simp [phi, one_div]
  rw [heq]
  exact h1.exp

private lemma contDiffOn_fSmooth : ContDiffOn ℝ ∞ fSmooth {0}ᶜ := by
  have h1 : ContDiffOn ℝ ∞ (fun x : Plane => (phi x : ℂ)) {0}ᶜ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_phi
  have h2 : ContDiffOn ℝ ∞ (fun x : Plane => Complex.I * (phi x : ℂ)) {0}ᶜ :=
    contDiffOn_const.mul h1
  exact Complex.contDiff_exp.comp_contDiffOn h2

private lemma contDiffOn_f : ContDiffOn ℝ ∞ f {0}ᶜ :=
  contDiffOn_fSmooth.congr fun x hx => by
    have hx' : x ≠ 0 := hx
    simp [f, hx']

private lemma contDiffOn_g_compl : ContDiffOn ℝ ∞ g {0}ᶜ := by
  have hphi : ContDiffOn ℝ ∞ (fun x : Plane => (phi x : ℂ)) {0}ᶜ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_phi
  have hne4 : ∀ x ∈ ({0}ᶜ : Set Plane), ‖x‖ ^ 4 ≠ 0 := fun x hx =>
    pow_ne_zero 4 (norm_ne_zero_iff.mpr hx)
  have hpow4 : ContDiff ℝ ∞ (fun x : Plane => ‖x‖ ^ 4) := by
    have : (fun x : Plane => ‖x‖ ^ 4) = fun x : Plane => (‖x‖ ^ 2) ^ 2 := by
      ext x; ring
    rw [this]
    exact contDiff_norm_sq.pow 2
  have hinv : ContDiffOn ℝ ∞ (fun x : Plane => ((-2 / ‖x‖ ^ 4 : ℝ) : ℂ)) {0}ᶜ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.div hpow4.contDiffOn hne4)
  have hlin : ContDiffOn ℝ ∞ (fun x : Plane => (x 0 : ℂ) + Complex.I * (x 1 : ℂ)) {0}ᶜ :=
    (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).contDiffOn.add
      (contDiffOn_const.mul
        (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).contDiffOn)
  exact (((contDiffOn_const.mul contDiffOn_fSmooth).mul hphi).mul hinv).mul hlin

private lemma contDiffOn_g : ContDiffOn ℝ ∞ g (ball 0 1 \ {0}) :=
  contDiffOn_g_compl.mono fun _ hx => hx.2

private lemma norm_g {x : Plane} (hx : x ≠ 0) : ‖g x‖ = 2 * phi x / ‖x‖ ^ 3 := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold g
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [show ‖Complex.exp (Complex.I * (phi x : ℂ))‖ = 1 from norm_fSmooth x, one_mul]
  rw [abs_of_pos (phi_pos x)]
  rw [show |-2 / ‖x‖ ^ 4| = 2 / ‖x‖ ^ 4 by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (pow_pos hnx 4)]]
  rw [norm_coord_complex x]
  field_simp

private lemma fderiv_f_apply {x : Plane} (hx : x ≠ 0) (v : Plane) :
    fderiv ℝ f x v = fSmooth x * (Complex.I * ((phi x * (-2 / ‖x‖ ^ 4) * inner ℝ x v : ℝ) : ℂ)) := by
  have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hnsq : HasFDerivAt (fun y : Plane => ‖y‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x :=
    (hasFDerivAt_id x).norm_sq
  have hinv : HasFDerivAt (fun y : Plane => (‖y‖ ^ 2)⁻¹)
      ((-((‖x‖ ^ 2) ^ 2)⁻¹) • ((2 : ℕ) • innerSL ℝ x)) x :=
    (hasDerivAt_inv hnx).comp_hasFDerivAt x hnsq
  have hphi : HasFDerivAt (Real.exp ∘ fun y : Plane => (‖y‖ ^ 2)⁻¹)
      (Real.exp (‖x‖ ^ 2)⁻¹ • ((-((‖x‖ ^ 2) ^ 2)⁻¹) • ((2 : ℕ) • innerSL ℝ x))) x :=
    (Real.hasDerivAt_exp (‖x‖ ^ 2)⁻¹).comp_hasFDerivAt x hinv
  have hphi' : HasFDerivAt phi
      (Real.exp (‖x‖ ^ 2)⁻¹ • ((-((‖x‖ ^ 2) ^ 2)⁻¹) • ((2 : ℕ) • innerSL ℝ x))) x := by
    have heq : phi = Real.exp ∘ fun y : Plane => (‖y‖ ^ 2)⁻¹ := by
      ext y; simp [phi, one_div]
    rwa [heq]
  have hcphi := Complex.ofRealCLM.hasFDerivAt.comp x hphi'
  have hmul := hcphi.const_mul Complex.I
  have hexp := ((Complex.hasDerivAt_exp (Complex.I * (phi x : ℂ))).hasFDerivAt.restrictScalars ℝ).comp x hmul
  have heq : f =ᶠ[nhds x] (Complex.exp ∘ fun y : Plane => Complex.I * (phi y : ℂ)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    have hy' : y ≠ 0 := hy
    simp [f, fSmooth, hy']
  have hf := (hexp.congr_of_eventuallyEq heq).fderiv
  rw [hf]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hpeq : Real.exp (‖x‖ ^ 2)⁻¹ = phi x := by simp [phi, one_div]
  rw [hpeq]
  have hreal : phi x * (-((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * inner ℝ x v)) =
      phi x * (-2 / ‖x‖ ^ 4) * inner ℝ x v := by
    field_simp
  rw [hreal]
  simp only [fSmooth]
  ring

private lemma fderiv_f_comb {x : Plane} (hx : x ≠ 0) :
    fderiv ℝ f x e₀ + Complex.I * fderiv ℝ f x e₁ = g x := by
  rw [fderiv_f_apply hx e₀, fderiv_f_apply hx e₁, inner_e₀, inner_e₁]
  simp only [g, fSmooth]
  push_cast
  ring

private noncomputable def TfCLM : 𝓓(disc, ℝ) →L[ℝ] ℂ :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume f

private noncomputable def Tf : 𝓓'(disc, ℂ) where
  toFun φ := TfCLM φ
  map_add' φ ψ := TfCLM.map_add φ ψ
  map_smul' c φ := TfCLM.map_smul c φ
  cont := TfCLM.continuous

private noncomputable def mulI : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ Complex.I).restrictScalars ℝ

private noncomputable def u : 𝓓'(disc, ℂ) :=
  Distribution.lineDerivCLM e₀ Tf + Distribution.mapCLM mulI (Distribution.lineDerivCLM e₁ Tf)

private lemma lineDerivCLM_apply_eq_fderiv (φ : 𝓓(disc, ℝ)) (v : Plane) (x : Plane) :
    (TestFunction.lineDerivCLM ℝ v φ : 𝓓(disc, ℝ)) x = fderiv ℝ φ x v := by
  rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le φ (by simp)]

private lemma integrable_fderiv_mul_f (φ : 𝓓(disc, ℝ)) (v : Plane) :
    Integrable (fun x : Plane => (fderiv ℝ φ x v : ℂ) * f x) volume := by
  let ψ : 𝓓(disc, ℝ) := TestFunction.lineDerivCLM ℝ v φ
  have hbase : Integrable (fun x : Plane => (ψ x : ℝ) • f x) volume :=
    TestFunction.integrable_bilin (ContinuousLinearMap.lsmul ℝ ℝ) locallyIntegrableOn_f ψ
  refine hbase.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [show ψ x = fderiv ℝ φ x v from lineDerivCLM_apply_eq_fderiv φ v x, Complex.real_smul]

private lemma u_apply (φ : 𝓓(disc, ℝ)) :
    u φ = - ∫ x : Plane, ((fderiv ℝ φ x e₀ : ℂ) + Complex.I * (fderiv ℝ φ x e₁ : ℂ)) * f x := by
  have hL : ∀ v : Plane, Distribution.lineDerivCLM v Tf φ =
      - ∫ x : Plane, (fderiv ℝ φ x v : ℂ) * f x := by
    intro v
    rw [Distribution.lineDerivCLM_apply]
    change - TfCLM (TestFunction.lineDerivCLM ℝ v φ) = _
    rw [TfCLM, TestFunction.integralAgainstBilinCLM_eq_integral locallyIntegrableOn_f]
    refine congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    change ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(disc, ℝ)) x) • f x = (fderiv ℝ φ x v : ℂ) * f x
    rw [lineDerivCLM_apply_eq_fderiv φ v x, Complex.real_smul]
  change Distribution.lineDerivCLM e₀ Tf φ + mulI (Distribution.lineDerivCLM e₁ Tf φ) = _
  rw [hL e₀, hL e₁]
  change (- ∫ x : Plane, (fderiv ℝ φ x e₀ : ℂ) * f x) +
      Complex.I * (- ∫ x : Plane, (fderiv ℝ φ x e₁ : ℂ) * f x) = _
  rw [mul_neg, ← neg_add, ← integral_const_mul,
    ← integral_add (integrable_fderiv_mul_f φ e₀) ((integrable_fderiv_mul_f φ e₁).const_mul Complex.I)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  ring

private lemma cauchy_schwarz_ball (h : Plane → ℝ) (hh : Continuous h) (hnn : ∀ x, 0 ≤ h x) :
    ∫ x in ball (0 : Plane) 1, h x ≤
      √(volume (ball (0 : Plane) 1)).toReal *
        √(∫ x in ball (0 : Plane) 1, (h x) ^ 2) := by
  set μ : Measure Plane := volume.restrict (ball (0 : Plane) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn hh.continuousOn
  have hM' : ∀ x ∈ closedBall (0 : Plane) 1, h x ≤ M := fun x hx => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hnn x)] using hM x hx
  have h1 : Integrable h μ :=
    Integrable.of_bound hh.aestronglyMeasurable (max M 0)
      ((ae_restrict_mem measurableSet_ball).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
        exact (hM' x (ball_subset_closedBall hx)).trans (le_max_left _ _))
  have h2 : Integrable (fun x => (h x) ^ 2) μ :=
    Integrable.of_bound (hh.pow 2).aestronglyMeasurable ((max M 0) ^ 2)
      ((ae_restrict_mem measurableSet_ball).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hnn x)
          ((hM' x (ball_subset_closedBall hx)).trans (le_max_left _ _)) 2)
  set a : ℝ := (volume (ball (0 : Plane) 1)).toReal
  set b : ℝ := ∫ x, h x ∂μ
  set c : ℝ := ∫ x, (h x) ^ 2 ∂μ
  have ha : 0 < a := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  have hb : 0 ≤ b := integral_nonneg hnn
  have hc : 0 ≤ c := integral_nonneg fun x => sq_nonneg (h x)
  set t : ℝ := b / a
  have hq : 0 ≤ ∫ x, (h x - t) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hExpand : ∫ x, (h x - t) ^ 2 ∂μ = c - 2 * t * b + t ^ 2 * a := by
    have hsub : Integrable (fun x => (h x) ^ 2 - 2 * t * h x) μ := h2.sub (h1.const_mul (2 * t))
    have heq : (fun x => (h x - t) ^ 2) = fun x => ((h x) ^ 2 - 2 * t * h x) + t ^ 2 := by
      ext x; ring
    rw [heq, integral_add hsub (integrable_const (t ^ 2)),
      integral_sub h2 (h1.const_mul (2 * t)), integral_const_mul, integral_const]
    simp [μ, a, b, c, smul_eq_mul, Measure.real]
    ring
  rw [hExpand] at hq
  have hsq : b ^ 2 ≤ a * c := by
    have ht : t = b / a := rfl
    rw [ht] at hq
    have hmul := mul_le_mul_of_nonneg_right hq ha.le
    have hsimp : (c - 2 * (b / a) * b + (b / a) ^ 2 * a) * a = a * c - b ^ 2 := by
      field_simp
      ring
    linarith
  calc b = √(b ^ 2) := (Real.sqrt_sq hb).symm
    _ ≤ √(a * c) := Real.sqrt_le_sqrt hsq
    _ = √a * √c := Real.sqrt_mul ha.le c

private lemma memNegSobolev_u (N : ℕ) (hN : 0 < N) : MemNegSobolev N u := by
  refine ⟨2 * √(volume (ball (0 : Plane) 1)).toReal, fun φ => ?_⟩
  rw [u_apply, norm_neg]
  have hsupp : Function.support
      (fun x : Plane => ((fderiv ℝ φ x e₀ : ℂ) + Complex.I * (fderiv ℝ φ x e₁ : ℂ)) * f x) ⊆
      ball 0 1 := by
    intro x hx
    by_contra hxb
    apply hx
    have hnt : x ∉ tsupport (fderiv ℝ φ) := fun h =>
      hxb (φ.tsupport_subset (tsupport_fderiv_subset ℝ h))
    simp [image_eq_zero_of_notMem_tsupport hnt]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by by_contra hne; exact hx (hsupp hne))]
  have hbound : ∀ x : Plane,
      ‖((fderiv ℝ φ x e₀ : ℂ) + Complex.I * (fderiv ℝ φ x e₁ : ℂ)) * f x‖ ≤
        2 * ‖fderiv ℝ φ x‖ := by
    intro x
    calc ‖((fderiv ℝ φ x e₀ : ℂ) + Complex.I * (fderiv ℝ φ x e₁ : ℂ)) * f x‖
        = ‖(fderiv ℝ φ x e₀ : ℂ) + Complex.I * (fderiv ℝ φ x e₁ : ℂ)‖ * ‖f x‖ := norm_mul _ _
      _ ≤ ‖(fderiv ℝ φ x e₀ : ℂ) + Complex.I * (fderiv ℝ φ x e₁ : ℂ)‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_f_le_one x) (norm_nonneg _)
      _ = ‖(fderiv ℝ φ x e₀ : ℂ) + Complex.I * (fderiv ℝ φ x e₁ : ℂ)‖ := mul_one _
      _ ≤ ‖(fderiv ℝ φ x e₀ : ℂ)‖ + ‖Complex.I * (fderiv ℝ φ x e₁ : ℂ)‖ := norm_add_le _ _
      _ = ‖fderiv ℝ φ x e₀‖ + ‖fderiv ℝ φ x e₁‖ := by simp [Complex.norm_I]
      _ ≤ ‖fderiv ℝ φ x‖ * ‖e₀‖ + ‖fderiv ℝ φ x‖ * ‖e₁‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ = 2 * ‖fderiv ℝ φ x‖ := by rw [norm_e₀, norm_e₁]; ring
  have hcont_fd : Continuous (fun x : Plane => ‖fderiv ℝ φ x‖) :=
    (φ.contDiff.continuous_fderiv (by simp)).norm
  have hint_fd : IntegrableOn (fun x : Plane => 2 * ‖fderiv ℝ φ x‖) (ball 0 1) volume :=
    ((hcont_fd.continuousOn.const_mul 2).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  calc ‖∫ x in ball 0 1, ((fderiv ℝ φ x e₀ : ℂ) + Complex.I * (fderiv ℝ φ x e₁ : ℂ)) * f x‖
      ≤ ∫ x in ball 0 1, 2 * ‖fderiv ℝ φ x‖ :=
        norm_integral_le_of_norm_le hint_fd (Filter.Eventually.of_forall hbound)
    _ = 2 * ∫ x in ball 0 1, ‖fderiv ℝ φ x‖ := integral_const_mul _ _
    _ ≤ 2 * (√(volume (ball (0 : Plane) 1)).toReal *
          √(∫ x in ball 0 1, ‖fderiv ℝ φ x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (cauchy_schwarz_ball _ hcont_fd (fun _ => norm_nonneg _))
          (by norm_num)
    _ = (2 * √(volume (ball (0 : Plane) 1)).toReal) *
          √(∫ x in ball 0 1, ‖fderiv ℝ φ x‖ ^ 2) := by ring
    _ ≤ (2 * √(volume (ball (0 : Plane) 1)).toReal) * sobolevNorm N φ := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
        have hcs_fd : HasCompactSupport (fun x : Plane => ‖fderiv ℝ φ x‖ ^ 2) :=
          (φ.hasCompactSupport.fderiv ℝ).mono fun x hx h0 => hx (by simp [h0])
        have hint_all : Integrable (fun x : Plane => ‖fderiv ℝ φ x‖ ^ 2) volume :=
          (hcont_fd.pow 2).integrable_of_hasCompactSupport hcs_fd
        have hstep1 : ∫ x in ball 0 1, ‖fderiv ℝ φ x‖ ^ 2 ≤
            ∫ x : Plane, ‖fderiv ℝ φ x‖ ^ 2 :=
          setIntegral_le_integral hint_all (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        have hstep2 : ∫ x : Plane, ‖fderiv ℝ φ x‖ ^ 2 =
            ∫ x : Plane, ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2 :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => by
            dsimp only
            rw [norm_iteratedFDeriv_one])
        have hstep3 : ∫ x : Plane, ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2 ≤
            ∑ j ∈ Finset.range (N + 1), ∫ x : Plane, ‖iteratedFDeriv ℝ j φ x‖ ^ 2 :=
          Finset.single_le_sum (f := fun j => ∫ x : Plane, ‖iteratedFDeriv ℝ j φ x‖ ^ 2)
            (fun j _ => integral_nonneg fun _ => sq_nonneg _)
            (Finset.mem_range.mpr (by omega))
        exact hstep1.trans (hstep2.le.trans hstep3)

private noncomputable def planeEquivProd : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma volume_preserving_planeEquivProd :
    MeasurePreserving planeEquivProd volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma planeEquivProd_apply (x : Plane) : planeEquivProd x = (x 0, x 1) := rfl

private lemma planeEquivProd_symm_apply (p : ℝ × ℝ) :
    planeEquivProd.symm p = p.1 • e₀ + p.2 • e₁ := by
  ext i
  fin_cases i <;> simp [planeEquivProd, e₀, e₁]

private lemma integral_deriv_1d_eq_zero (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hcs : HasCompactSupport γ) :
    ∫ t : ℝ, deriv γ t = 0 := by
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max R 0 + 1
  have hM : 0 < M := by positivity
  have hsupp : Function.support (deriv γ) ⊆ Ioc (-M) M := by
    intro t ht
    by_contra hmem
    apply ht
    have hgt : R < |t| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hmem
      rcases hmem with h | h
      · rw [abs_of_neg (by linarith)]; linarith [le_max_left R 0]
      · rw [abs_of_pos (by linarith)]; linarith [le_max_left R 0]
    have hnt : t ∉ tsupport γ := fun h => by
      have := hR h
      simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      linarith
    have hzero : γ =ᶠ[nhds t] 0 := by
      filter_upwards [(isClosed_tsupport γ).isOpen_compl.mem_nhds hnt] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    exact (hzero.deriv_eq).trans (deriv_const t 0)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => by by_contra hne; exact ht (hsupp hne))]
  rw [← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  have hcont_d : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun t _ => (hγ.differentiable (by simp)).differentiableAt)
    (hcont_d.intervalIntegrable _ _)]
  have hzero_at : ∀ t : ℝ, R < |t| → γ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have := hR hm
      simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      linarith
  have hpos : γ M = 0 := hzero_at M (by rw [abs_of_pos hM]; linarith [le_max_left R 0])
  have hneg : γ (-M) = 0 := hzero_at (-M) (by rw [abs_neg, abs_of_pos hM]; linarith [le_max_left R 0])
  rw [hpos, hneg, sub_self]

private lemma integral_fderiv_e_eq_zero (h : Plane → ℂ)
    (hh : ContDiff ℝ ∞ h) (hcs : HasCompactSupport h) (j : Fin 2) :
    ∫ x : Plane, fderiv ℝ h x (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  set F : Plane → ℂ := fun x => fderiv ℝ h x (EuclideanSpace.single j (1 : ℝ))
  have hF_cont : Continuous F :=
    (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have hF_cs : HasCompactSupport F :=
    (hcs.fderiv ℝ).mono fun x hx h0 => hx (by simp [F, h0])
  have hF_int : Integrable F volume := hF_cont.integrable_of_hasCompactSupport hF_cs
  have hmp : MeasurePreserving planeEquivProd.symm volume volume :=
    volume_preserving_planeEquivProd.symm
  rw [← hmp.integral_comp' (g := F)]
  have hFp_int : Integrable (fun p : ℝ × ℝ => F (planeEquivProd.symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb planeEquivProd.symm.measurableEmbedding).mpr hF_int
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  fin_cases j
  · rw [MeasureTheory.integral_prod_symm _ hFp_int]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    set γ : ℝ → ℂ := fun t => h (t • e₀ + y • e₁)
    have hγ_eq : ∀ t : ℝ, F (planeEquivProd.symm (t, y)) = deriv γ t := by
      intro t
      rw [planeEquivProd_symm_apply]
      have hline : HasDerivAt (fun s : ℝ => s • e₀ + y • e₁) e₀ t := by
        simpa using ((hasDerivAt_id t).smul_const e₀).add_const (y • e₁)
      have hcomp := (hh.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hline
      exact hcomp.deriv.symm
    simp_rw [hγ_eq]
    have hγ_cd : ContDiff ℝ ∞ γ :=
      hh.comp ((contDiff_id.smul contDiff_const).add contDiff_const)
    have hγ_cs : HasCompactSupport γ := by
      obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : Plane)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (max R 0)) ?_
      intro t ht
      simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      have hmem : t • e₀ + y • e₁ ∈ tsupport h := subset_tsupport h ht
      have hle : ‖t • e₀ + y • e₁‖ ≤ R := by
        simpa [mem_closedBall, dist_zero_right] using hR hmem
      have hcoord : |t| ≤ ‖t • e₀ + y • e₁‖ := by
        have hns := norm_sq_eq (t • e₀ + y • e₁)
        have h0 : (t • e₀ + y • e₁) 0 = t := by simp [e₀, e₁]
        have h1 : (t • e₀ + y • e₁) 1 = y := by simp [e₀, e₁]
        rw [h0, h1] at hns
        nlinarith [sq_abs t, sq_nonneg y, norm_nonneg (t • e₀ + y • e₁)]
      exact hcoord.trans (hle.trans (le_max_left R 0))
    exact integral_deriv_1d_eq_zero γ hγ_cd hγ_cs
  · rw [MeasureTheory.integral_prod _ hFp_int]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    set γ : ℝ → ℂ := fun t => h (x • e₀ + t • e₁)
    have hγ_eq : ∀ t : ℝ, F (planeEquivProd.symm (x, t)) = deriv γ t := by
      intro t
      rw [planeEquivProd_symm_apply]
      have hline : HasDerivAt (fun s : ℝ => x • e₀ + s • e₁) e₁ t := by
        simpa using ((hasDerivAt_id t).smul_const e₁).const_add (x • e₀)
      have hcomp := (hh.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hline
      exact hcomp.deriv.symm
    simp_rw [hγ_eq]
    have hγ_cd : ContDiff ℝ ∞ γ :=
      hh.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hγ_cs : HasCompactSupport γ := by
      obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : Plane)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (max R 0)) ?_
      intro t ht
      simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      have hmem : x • e₀ + t • e₁ ∈ tsupport h := subset_tsupport h ht
      have hle : ‖x • e₀ + t • e₁‖ ≤ R := by
        simpa [mem_closedBall, dist_zero_right] using hR hmem
      have hcoord : |t| ≤ ‖x • e₀ + t • e₁‖ := by
        have hns := norm_sq_eq (x • e₀ + t • e₁)
        have h0 : (x • e₀ + t • e₁) 0 = x := by simp [e₀, e₁]
        have h1 : (x • e₀ + t • e₁) 1 = t := by simp [e₀, e₁]
        rw [h0, h1] at hns
        nlinarith [sq_abs t, sq_nonneg x, norm_nonneg (x • e₀ + t • e₁)]
      exact hcoord.trans (hle.trans (le_max_left R 0))
    exact integral_deriv_1d_eq_zero γ hγ_cd hγ_cs

private lemma isSmoothOffOrigin_u : IsSmoothOffOrigin u g := by
  refine ⟨contDiffOn_g, fun φ h0 => ?_⟩
  set h : Plane → ℂ := fun x => (φ x : ℂ) * f x
  have hh_cd : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have heq : h =ᶠ[nhds (0 : Plane)] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h0] with y hy
        simp [h, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · have h1 : ContDiffAt ℝ ∞ (fun y : Plane => (φ y : ℂ)) x :=
        (Complex.ofRealCLM.contDiff.comp φ.contDiff).contDiffAt
      have h2 : ContDiffAt ℝ ∞ f x :=
        contDiffOn_f.contDiffAt (isOpen_compl_singleton.mem_nhds hx)
      exact h1.mul h2
  have hh_cs : HasCompactSupport h :=
    φ.hasCompactSupport.mono fun x hx hφx => hx (by simp [h, hφx])
  have hprod : ∀ (x : Plane) (v : Plane),
      fderiv ℝ h x v = (fderiv ℝ φ x v : ℂ) * f x + (φ x : ℂ) * fderiv ℝ f x v := by
    intro x v
    by_cases hx : x = 0
    · subst hx
      have heq_φ : (φ : Plane → ℝ) =ᶠ[nhds (0 : Plane)] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h0] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have heq_h : h =ᶠ[nhds (0 : Plane)] 0 := by
        filter_upwards [heq_φ] with y hy
        simp [h, hy]
      simp [heq_h.fderiv_eq, heq_φ.fderiv_eq, image_eq_zero_of_notMem_tsupport h0]
    · have h1 : HasFDerivAt (fun y : Plane => (φ y : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x
          (φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt f (fderiv ℝ f x) x :=
        ((contDiffOn_f.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt
          (by simp)).hasFDerivAt
      have hm := h1.mul h2
      change fderiv ℝ ((fun y : Plane => (φ y : ℂ)) * f) x v = _
      rw [hm.fderiv]
      simp [add_comm, mul_comm]
  have hzero0 : ∫ x : Plane, fderiv ℝ h x e₀ = 0 := integral_fderiv_e_eq_zero h hh_cd hh_cs 0
  have hzero1 : ∫ x : Plane, fderiv ℝ h x e₁ = 0 := integral_fderiv_e_eq_zero h hh_cd hh_cs 1
  have hcomb : ∫ x : Plane, (fderiv ℝ h x e₀ + Complex.I * fderiv ℝ h x e₁) = 0 := by
    have hi0 : Integrable (fun x : Plane => fderiv ℝ h x e₀) volume :=
      ((hh_cd.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        ((hh_cs.fderiv ℝ).mono fun x hx h0' => hx (by simp [h0']))
    have hi1 : Integrable (fun x : Plane => fderiv ℝ h x e₁) volume :=
      ((hh_cd.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        ((hh_cs.fderiv ℝ).mono fun x hx h0' => hx (by simp [h0']))
    rw [integral_add hi0 (hi1.const_mul Complex.I), integral_const_mul, hzero0, hzero1]
    simp
  have hpt : ∀ x : Plane,
      fderiv ℝ h x e₀ + Complex.I * fderiv ℝ h x e₁ =
        ((fderiv ℝ φ x e₀ : ℂ) + Complex.I * (fderiv ℝ φ x e₁ : ℂ)) * f x + φ x • g x := by
    intro x
    rw [hprod x e₀, hprod x e₁]
    by_cases hx : x = 0
    · subst hx
      simp [image_eq_zero_of_notMem_tsupport h0]
      ring
    · have hfg := fderiv_f_comb hx
      rw [Complex.real_smul]
      calc (fderiv ℝ φ x e₀ : ℂ) * f x + (φ x : ℂ) * fderiv ℝ f x e₀ +
              Complex.I * ((fderiv ℝ φ x e₁ : ℂ) * f x + (φ x : ℂ) * fderiv ℝ f x e₁)
          = ((fderiv ℝ φ x e₀ : ℂ) + Complex.I * (fderiv ℝ φ x e₁ : ℂ)) * f x +
              (φ x : ℂ) * (fderiv ℝ f x e₀ + Complex.I * fderiv ℝ f x e₁) := by ring
        _ = ((fderiv ℝ φ x e₀ : ℂ) + Complex.I * (fderiv ℝ φ x e₁ : ℂ)) * f x +
              (φ x : ℂ) * g x := by rw [hfg]
  have hint_A : Integrable
      (fun x : Plane => ((fderiv ℝ φ x e₀ : ℂ) + Complex.I * (fderiv ℝ φ x e₁ : ℂ)) * f x) volume :=
    ((integrable_fderiv_mul_f φ e₀).add ((integrable_fderiv_mul_f φ e₁).const_mul Complex.I)).congr
      (Filter.Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring)
  have hint_B : Integrable (fun x : Plane => φ x • g x) volume := by
    have hcont_B : Continuous (fun x : Plane => φ x • g x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x = 0
      · subst hx
        have heq : (fun y : Plane => φ y • g y) =ᶠ[nhds (0 : Plane)] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h0] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr heq.symm
      · exact φ.continuous.continuousAt.smul
          (contDiffOn_g_compl.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).continuousAt
    have hcs_B : HasCompactSupport (fun x : Plane => φ x • g x) :=
      φ.hasCompactSupport.smul_right
    exact hcont_B.integrable_of_hasCompactSupport hcs_B
  simp_rw [hpt] at hcomb
  rw [integral_add hint_A hint_B] at hcomb
  rw [u_apply]
  have hAB : - ∫ x : Plane, ((fderiv ℝ φ x e₀ : ℂ) + Complex.I * (fderiv ℝ φ x e₁ : ℂ)) * f x =
      ∫ x : Plane, φ x • g x := by
    rw [eq_neg_of_add_eq_zero_left hcomb]
    simp
  rw [hAB]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  have hnt : x ∉ tsupport φ := fun hm =>
    hx ⟨φ.tsupport_subset hm, fun hxeq => h0 (hxeq ▸ hm)⟩
  simp [image_eq_zero_of_notMem_tsupport hnt]

private lemma not_integrableOn_g (k : ℕ) (r : ℝ) (hr : 0 < r) :
    ¬ IntegrableOn (fun x : Plane => ‖x‖ ^ (2 * k) * ‖g x‖ ^ 2) (ball 0 r \ {0}) := by
  intro hint
  have hfin : ∫⁻ x in ball (0 : Plane) r \ {0},
      ENNReal.ofReal (‖x‖ ^ (2 * k) * ‖g x‖ ^ 2) < ⊤ := by
    have h := hint.hasFiniteIntegral
    have heq : ∀ x : Plane, ‖‖x‖ ^ (2 * k) * ‖g x‖ ^ 2‖ₑ =
        ENNReal.ofReal (‖x‖ ^ (2 * k) * ‖g x‖ ^ 2) := fun x =>
      Real.enorm_eq_ofReal (mul_nonneg (pow_nonneg (norm_nonneg x) _) (sq_nonneg _))
    simpa [HasFiniteIntegral, heq] using h
  set M : ℝ := (∫⁻ x in ball (0 : Plane) r \ {0},
      ENNReal.ofReal (‖x‖ ^ (2 * k) * ‖g x‖ ^ 2)).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  set ck : ℝ := 4 * (2 ^ (k + 1) / ((k + 1).factorial : ℝ))
  have hck_pos : 0 < ck := by positivity
  set δ : ℝ := min (min (r / 4) 1) (ck / (64 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) one_pos) (by positivity)
  have hδ_r : δ ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_one : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_c : δ ≤ ck / (64 * (M + 1)) := min_le_right _ _
  set Q : Set Plane := planeEquivProd ⁻¹' (Icc (δ / 2) δ ×ˢ Icc (δ / 2) δ)
  have hQ_meas : MeasurableSet Q :=
    planeEquivProd.measurable (measurableSet_Icc.prod measurableSet_Icc)
  have hQ_sub : Q ⊆ ball (0 : Plane) r \ {0} := by
    intro x hx
    simp only [Q, mem_preimage, mem_prod, mem_Icc, planeEquivProd_apply] at hx
    have hsq : ‖x‖ ^ 2 ≤ 2 * δ ^ 2 := by
      rw [norm_sq_eq]
      nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
    refine ⟨?_, ?_⟩
    · simp only [mem_ball, dist_zero_right]
      nlinarith [norm_nonneg x]
    · rw [mem_singleton_iff]
      intro hxeq
      have : x 0 = 0 := by simp [hxeq]
      linarith [hx.1.1]
  have hQ_vol : volume Q = ENNReal.ofReal (δ ^ 2 / 4) := by
    rw [volume_preserving_planeEquivProd.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have hlower : ∀ x ∈ Q, ck / (16 * δ ^ 8) ≤ ‖x‖ ^ (2 * k) * ‖g x‖ ^ 2 := by
    intro x hx
    have hx_ne : x ≠ 0 := (hQ_sub hx).2
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    simp only [Q, mem_preimage, mem_prod, mem_Icc, planeEquivProd_apply] at hx
    have hsq : ‖x‖ ^ 2 ≤ 2 * δ ^ 2 := by
      rw [norm_sq_eq]
      nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
    have hpow8 : ‖x‖ ^ 8 ≤ 16 * δ ^ 8 := by
      calc ‖x‖ ^ 8 = (‖x‖ ^ 2) ^ 4 := by ring
        _ ≤ (2 * δ ^ 2) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) hsq 4
        _ = 16 * δ ^ 8 := by ring
    have hexp : (2 / ‖x‖ ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ phi x ^ 2 := by
      have h1 : phi x ^ 2 = Real.exp (2 / ‖x‖ ^ 2) := by
        rw [phi, sq, ← Real.exp_add]
        congr 1; ring
      rw [h1]
      exact Real.pow_div_factorial_le_exp (2 / ‖x‖ ^ 2) (by positivity) (k + 1)
    have hval : ‖x‖ ^ (2 * k) * ‖g x‖ ^ 2 = 4 * (‖x‖ ^ (2 * k) / ‖x‖ ^ 6) * phi x ^ 2 := by
      rw [norm_g hx_ne]
      ring
    rw [hval]
    calc ck / (16 * δ ^ 8)
        ≤ ck / ‖x‖ ^ 8 := div_le_div_of_nonneg_left hck_pos.le (pow_pos hnx 8) hpow8
      _ = 4 * (‖x‖ ^ (2 * k) / ‖x‖ ^ 6) * ((2 / ‖x‖ ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
          simp only [ck, div_pow, ← pow_mul]
          field_simp
          ring
      _ ≤ 4 * (‖x‖ ^ (2 * k) / ‖x‖ ^ 6) * phi x ^ 2 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hle_lint : ENNReal.ofReal (ck / (64 * δ ^ 6)) ≤
      ∫⁻ x in ball (0 : Plane) r \ {0}, ENNReal.ofReal (‖x‖ ^ (2 * k) * ‖g x‖ ^ 2) := by
    calc ENNReal.ofReal (ck / (64 * δ ^ 6))
        = ENNReal.ofReal (ck / (16 * δ ^ 8)) * ENNReal.ofReal (δ ^ 2 / 4) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp; ring
      _ = ∫⁻ _ in Q, ENNReal.ofReal (ck / (16 * δ ^ 8)) := by
          rw [setLIntegral_const, hQ_vol]
      _ ≤ ∫⁻ x in Q, ENNReal.ofReal (‖x‖ ^ (2 * k) * ‖g x‖ ^ 2) := by
          refine setLIntegral_mono' hQ_meas fun x hx => ENNReal.ofReal_le_ofReal (hlower x hx)
      _ ≤ ∫⁻ x in ball (0 : Plane) r \ {0}, ENNReal.ofReal (‖x‖ ^ (2 * k) * ‖g x‖ ^ 2) :=
          lintegral_mono_set hQ_sub
  have hle_real : ck / (64 * δ ^ 6) ≤ M := by
    have := ENNReal.toReal_mono hfin.ne hle_lint
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hδ6_le : δ ^ 6 ≤ δ := by
    calc δ ^ 6 = δ * δ ^ 5 := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hδ_pos.le hδ_one) hδ_pos.le
      _ = δ := mul_one δ
  have hbig : M + 1 ≤ ck / (64 * δ ^ 6) := by
    have h1 : 64 * (M + 1) * δ ^ 6 ≤ ck := by
      have h2 : 64 * (M + 1) * δ ≤ ck := by
        have := mul_le_mul_of_nonneg_left hδ_c (by positivity : 0 ≤ 64 * (M + 1))
        field_simp at this
        linarith
      nlinarith [hδ6_le]
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

end OMA.P_mo_457020_c2

theorem OMA.solution : type_of% @OMA.S_mo_457020_c2.main := by
  intro N hN r hr _hr1 ⟨k, hk⟩
  exact OMA.P_mo_457020_c2.not_integrableOn_g k r hr
    (hk OMA.P_mo_457020_c2.u OMA.P_mo_457020_c2.g
      (OMA.P_mo_457020_c2.memNegSobolev_u N hN)
      OMA.P_mo_457020_c2.isSmoothOffOrigin_u)
