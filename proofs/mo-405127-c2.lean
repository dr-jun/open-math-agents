import OMAStatements.S_mo_405127_c2

namespace OMA.P_mo_405127_c2

open MeasureTheory Complex
open scoped ENNReal InnerProductSpace Real

private noncomputable abbrev μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private instance : IsFiniteMeasure μ := by
  constructor
  simp [μ, Real.volume_Icc]

private abbrev V : Type := Lp ℂ 2 μ

private abbrev G : Type := Multiplicative ℤ

private instance : TopologicalSpace G := ⊥
private instance : DiscreteTopology G := ⟨rfl⟩
private instance : IsTopologicalGroup G :=
  { continuous_mul := continuous_of_discreteTopology
    continuous_inv := continuous_of_discreteTopology }

private instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma memLp_mulC (φ : C(AddCircle (1 : ℝ), ℂ)) (f : V) :
    MemLp (fun x : ℝ => φ (x : AddCircle (1 : ℝ)) * f x) 2 μ := by
  have hcont : Continuous (fun x : ℝ => φ (x : AddCircle (1 : ℝ))) :=
    φ.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
  refine ((Lp.memLp f).norm.const_mul ‖φ‖).mono'
    (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm (x : AddCircle (1 : ℝ))) (norm_nonneg _)

private noncomputable def mulCFun (φ : C(AddCircle (1 : ℝ), ℂ)) (f : V) : V :=
  (memLp_mulC φ f).toLp (fun x : ℝ => φ (x : AddCircle (1 : ℝ)) * f x)

private lemma mulCFun_coeFn (φ : C(AddCircle (1 : ℝ), ℂ)) (f : V) :
    (mulCFun φ f : ℝ → ℂ) =ᵐ[μ] fun x => φ (x : AddCircle (1 : ℝ)) * f x :=
  (memLp_mulC φ f).coeFn_toLp

private lemma norm_mulCFun_le (φ : C(AddCircle (1 : ℝ), ℂ)) (f : V) :
    ‖mulCFun φ f‖ ≤ ‖φ‖ * ‖f‖ := by
  have h1 : ‖mulCFun φ f‖ = (eLpNorm (fun x : ℝ => φ (x : AddCircle (1 : ℝ)) * f x) 2 μ).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (mulCFun_coeFn φ f)]
  have h2 : ‖f‖ = (eLpNorm (f : ℝ → ℂ) 2 μ).toReal := Lp.norm_def f
  rw [h1, h2]
  have hle : eLpNorm (fun x : ℝ => φ (x : AddCircle (1 : ℝ)) * f x) 2 μ ≤
      ENNReal.ofReal ‖φ‖ * eLpNorm (f : ℝ → ℂ) 2 μ := by
    calc eLpNorm (fun x : ℝ => φ (x : AddCircle (1 : ℝ)) * f x) 2 μ
        ≤ eLpNorm (fun x : ℝ => ‖φ‖ * ‖f x‖) 2 μ := by
          refine eLpNorm_mono_ae (Filter.Eventually.of_forall fun x => ?_)
          rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm _) (norm_nonneg _)
      _ = ENNReal.ofReal ‖φ‖ * eLpNorm (fun x : ℝ => ‖f x‖) 2 μ := by
          change eLpNorm (‖φ‖ • fun x : ℝ => ‖f x‖) 2 μ = _
          rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (norm_nonneg _)]
      _ = ENNReal.ofReal ‖φ‖ * eLpNorm (f : ℝ → ℂ) 2 μ := by
          rw [eLpNorm_norm]
  have hfin : ENNReal.ofReal ‖φ‖ * eLpNorm (f : ℝ → ℂ) 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
  calc (eLpNorm (fun x : ℝ => φ (x : AddCircle (1 : ℝ)) * f x) 2 μ).toReal
      ≤ (ENNReal.ofReal ‖φ‖ * eLpNorm (f : ℝ → ℂ) 2 μ).toReal := ENNReal.toReal_mono hfin hle
    _ = ‖φ‖ * (eLpNorm (f : ℝ → ℂ) 2 μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]

private noncomputable def mulCLM (φ : C(AddCircle (1 : ℝ), ℂ)) : V →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := mulCFun φ
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [mulCFun_coeFn φ (f + g), Lp.coeFn_add (mulCFun φ f) (mulCFun φ g),
          mulCFun_coeFn φ f, mulCFun_coeFn φ g, Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [mulCFun_coeFn φ (c • f), Lp.coeFn_smul c (mulCFun φ f),
          mulCFun_coeFn φ f, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        simp [h1, h2, h3, h4, mul_left_comm] }
    ‖φ‖ (norm_mulCFun_le φ)

private lemma mulCLM_coeFn (φ : C(AddCircle (1 : ℝ), ℂ)) (f : V) :
    (mulCLM φ f : ℝ → ℂ) =ᵐ[μ] fun x => φ (x : AddCircle (1 : ℝ)) * f x :=
  mulCFun_coeFn φ f

private lemma mulCLM_one (f : V) : mulCLM 1 f = f := by
  apply Lp.ext
  filter_upwards [mulCLM_coeFn 1 f] with x hx
  simp [hx]

private lemma mulCLM_mul (φ ψ : C(AddCircle (1 : ℝ), ℂ)) (f : V) :
    mulCLM (φ * ψ) f = mulCLM φ (mulCLM ψ f) := by
  apply Lp.ext
  filter_upwards [mulCLM_coeFn (φ * ψ) f, mulCLM_coeFn φ (mulCLM ψ f), mulCLM_coeFn ψ f]
    with x h1 h2 h3
  simp [h1, h2, h3, mul_assoc]

private lemma mulCLM_add_left (φ ψ : C(AddCircle (1 : ℝ), ℂ)) (f : V) :
    mulCLM (φ + ψ) f = mulCLM φ f + mulCLM ψ f := by
  apply Lp.ext
  filter_upwards [mulCLM_coeFn (φ + ψ) f, Lp.coeFn_add (mulCLM φ f) (mulCLM ψ f),
    mulCLM_coeFn φ f, mulCLM_coeFn ψ f] with x h1 h2 h3 h4
  rw [h1, ContinuousMap.add_apply, h2, Pi.add_apply, h3, h4, add_mul]

private lemma mulCLM_smul_left (c : ℂ) (φ : C(AddCircle (1 : ℝ), ℂ)) (f : V) :
    mulCLM (c • φ) f = c • mulCLM φ f := by
  apply Lp.ext
  filter_upwards [mulCLM_coeFn (c • φ) f, Lp.coeFn_smul c (mulCLM φ f),
    mulCLM_coeFn φ f] with x h1 h2 h3
  simp [h1, h2, h3, mul_assoc]

private lemma norm_fourier_one (n : ℤ) (z : AddCircle (1 : ℝ)) : ‖fourier n z‖ = 1 := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    rw [fourier_coe_apply]
    have harg : (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ)) =
        (((2 * π * (n : ℝ) * x : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma fourier_add_eq (m n : ℤ) :
    fourier (T := (1 : ℝ)) (m + n) = fourier (T := (1 : ℝ)) m * fourier (T := (1 : ℝ)) n := by
  ext z
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    simp only [ContinuousMap.mul_apply, fourier_coe_apply, Int.cast_add, ← Complex.exp_add]
    congr 1; push_cast; ring

private lemma fourier_zero_eq : fourier (T := (1 : ℝ)) 0 = 1 := by
  ext z
  induction z using QuotientAddGroup.induction_on with
  | H x => simp

private noncomputable def ρ : Representation ℂ G V where
  toFun g := (mulCLM (fourier (T := (1 : ℝ)) (Multiplicative.toAdd g))).toLinearMap
  map_one' := by
    apply LinearMap.ext; intro f
    change mulCLM (fourier (T := (1 : ℝ)) 0) f = f
    rw [fourier_zero_eq, mulCLM_one]
  map_mul' g h := by
    apply LinearMap.ext; intro f
    change mulCLM (fourier (T := (1 : ℝ)) (Multiplicative.toAdd g + Multiplicative.toAdd h)) f =
      mulCLM (fourier (T := (1 : ℝ)) (Multiplicative.toAdd g))
        (mulCLM (fourier (T := (1 : ℝ)) (Multiplicative.toAdd h)) f)
    rw [fourier_add_eq, mulCLM_mul]

private lemma inner_ρ (g : G) (f h : V) : ⟪ρ g f, ρ g h⟫_ℂ = ⟪f, h⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulCLM_coeFn (fourier (T := (1 : ℝ)) (Multiplicative.toAdd g)) f,
    mulCLM_coeFn (fourier (T := (1 : ℝ)) (Multiplicative.toAdd g)) h] with x hf hh
  change ⟪(mulCLM (fourier (T := (1 : ℝ)) (Multiplicative.toAdd g)) f) x,
    (mulCLM (fourier (T := (1 : ℝ)) (Multiplicative.toAdd g)) h) x⟫_ℂ = ⟪f x, h x⟫_ℂ
  rw [hf, hh, RCLike.inner_apply, RCLike.inner_apply]
  have hnorm : ‖fourier (T := (1 : ℝ)) (Multiplicative.toAdd g) (x : AddCircle (1 : ℝ))‖ = 1 :=
    norm_fourier_one _ _
  have hmul : starRingEnd ℂ (fourier (T := (1 : ℝ)) (Multiplicative.toAdd g) (x : AddCircle (1 : ℝ))) *
      fourier (T := (1 : ℝ)) (Multiplicative.toAdd g) (x : AddCircle (1 : ℝ)) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  simp only [map_mul]
  calc (fourier (T := (1 : ℝ)) (Multiplicative.toAdd g) (x : AddCircle (1 : ℝ)) * h x) *
        (starRingEnd ℂ (fourier (T := (1 : ℝ)) (Multiplicative.toAdd g) (x : AddCircle (1 : ℝ))) *
          starRingEnd ℂ (f x))
      = (starRingEnd ℂ (fourier (T := (1 : ℝ)) (Multiplicative.toAdd g) (x : AddCircle (1 : ℝ))) *
          fourier (T := (1 : ℝ)) (Multiplicative.toAdd g) (x : AddCircle (1 : ℝ))) *
        (h x * starRingEnd ℂ (f x)) := by ring
    _ = h x * starRingEnd ℂ (f x) := by rw [hmul, one_mul]

private lemma ρ_continuous : Continuous (fun p : G × V => ρ p.1 p.2) :=
  continuous_prod_of_discrete_left.mpr fun g =>
    (mulCLM (fourier (T := (1 : ℝ)) (Multiplicative.toAdd g))).continuous

private noncomputable def constOne : V :=
  (memLp_const (1 : ℂ) (μ := μ) (p := 2)).toLp (fun _ => (1 : ℂ))

private noncomputable def basisVec (k : ℕ) : V :=
  mulCLM (fourier (T := (1 : ℝ)) (k : ℤ)) constOne

private lemma basisVec_orthonormal : Orthonormal ℂ basisVec := by
  rw [orthonormal_iff_ite]
  intro k m
  rw [L2.inner_def]
  have hae : (fun x : ℝ => ⟪basisVec k x, basisVec m x⟫_ℂ) =ᵐ[μ]
      fun x : ℝ => Complex.exp (2 * (π : ℂ) * I * ((m : ℤ) - (k : ℤ) : ℤ) * x) := by
    filter_upwards [mulCLM_coeFn (fourier (T := (1 : ℝ)) (k : ℤ)) constOne,
      mulCLM_coeFn (fourier (T := (1 : ℝ)) (m : ℤ)) constOne,
      (memLp_const (1 : ℂ) (μ := μ) (p := 2)).coeFn_toLp] with x hk hm h1
    change ⟪(mulCLM (fourier (T := (1 : ℝ)) (k : ℤ)) constOne) x,
      (mulCLM (fourier (T := (1 : ℝ)) (m : ℤ)) constOne) x⟫_ℂ = _
    rw [hk, hm, constOne, h1, mul_one, mul_one, RCLike.inner_apply,
        fourier_coe_apply, fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one, Int.cast_natCast, ← Complex.exp_conj]
    have hc : starRingEnd ℂ (2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ)) =
        -(2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ)) := by
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [hc, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [integral_congr_ae hae, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  by_cases hkm : k = m
  · subst hkm
    simp
  · simp only [hkm, ↓reduceIte]
    set c : ℂ := 2 * (π : ℂ) * I * ((m : ℤ) - (k : ℤ) : ℤ)
    have hc_ne : c ≠ 0 := by
      have hmk : (m : ℤ) - (k : ℤ) ≠ 0 := by omega
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp [c, hpi, Complex.I_ne_zero]
      exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hkm)
    have hfun : (fun x : ℝ => Complex.exp (2 * (π : ℂ) * I * ((m : ℤ) - (k : ℤ) : ℤ) * x)) =
        fun x : ℝ => Complex.exp (c * x) := rfl
    rw [hfun, integral_exp_mul_complex hc_ne]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hexp : Complex.exp c = 1 := by
      have hrewrite : c = (((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (π : ℂ) * I) := by
        simp [c]; ring
      rw [hrewrite, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp, sub_self, zero_div]

private lemma not_finDim : ¬ FiniteDimensional ℂ V := by
  intro hfd
  have hli : LinearIndependent ℂ basisVec := basisVec_orthonormal.linearIndependent
  have hfin : Finite ℕ := hli.finite
  exact not_finite ℕ

private lemma hasTopComplements : OMA.S_mo_405127_c2.HasTopComplements ρ := by
  intro W hW
  refine ⟨Wᗮ, ⟨Submodule.isClosed_orthogonal W, ?_⟩, ?_⟩
  · intro g v hv
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro w hw
    have hinv : ρ g⁻¹ w ∈ W := hW.2 g⁻¹ w hw
    have h0 : ⟪ρ g⁻¹ w, v⟫_ℂ = 0 := hv (ρ g⁻¹ w) hinv
    have h1 : ⟪w, ρ g v⟫_ℂ = ⟪ρ g⁻¹ w, v⟫_ℂ := by
      have := inner_ρ g⁻¹ w (ρ g v)
      have hgg : ρ g⁻¹ (ρ g v) = v := by
        change (ρ g⁻¹ * ρ g) v = v
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      rw [hgg] at this
      exact this.symm
    rw [h1, h0]
  · have : CompleteSpace W := hW.1.completeSpace_coe
    exact Submodule.isCompl_orthogonal (𝕜 := ℂ) (K := W)

private lemma not_isSumOfTopIrreducibles : ¬ OMA.S_mo_405127_c2.IsSumOfTopIrreducibles ρ := by
  rintro ⟨ι, W, hIrr, _, hDense⟩
  have hne_i : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hbot : (⨆ i : ι, W i) = ⊥ := by simp
    rw [hbot] at hDense
    have htop : (⊥ : Submodule ℂ V) = ⊤ := by
      rw [← hDense]
      exact (isClosed_singleton (x := (0 : V))).submodule_topologicalClosure_eq.symm
    have he0 : basisVec 0 ≠ 0 := by
      intro hz
      have := basisVec_orthonormal.1 0
      rw [hz, norm_zero] at this
      norm_num at this
    have : basisVec 0 ∈ (⊥ : Submodule ℂ V) := by rw [htop]; trivial
    exact he0 (by simpa using this)
  obtain ⟨i⟩ := hne_i
  obtain ⟨hWsub, hWne, hWmin⟩ := hIrr i
  obtain ⟨f, hfW, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  have hsq_int : Integrable (fun x : ℝ => ‖f x‖ ^ 2) μ := by
    have := (Lp.memLp f).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.rpow_two] using this
  let g : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun x => ‖f x‖ ^ 2)
  have hg_int : Integrable g volume := (integrable_indicator_iff measurableSet_Icc).mpr hsq_int
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x =>
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
  let F : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, g x
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_primitive (fun a b => hg_int.intervalIntegrable) 0
  have hF_mono : MonotoneOn F (Set.Icc 0 1) := by
    intro x hx y hy hxy
    dsimp [F]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_int.intervalIntegrable (a := 0) (b := x))
      (hg_int.intervalIntegrable (a := x) (b := y))
    have hnonneg : 0 ≤ ∫ t in x..y, g t :=
      intervalIntegral.integral_nonneg hxy (fun t _ => hg_nonneg t)
    linarith
  have hF_zero : F 0 = 0 := by simp [F]
  have hF_one_eq : F 1 = ∫ x in Set.Icc (0 : ℝ) 1, ‖f x‖ ^ 2 := by
    dsimp [F]
    rw [intervalIntegral.integral_of_le (zero_le_one' ℝ),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    simp [g, hx]
  have hF_one_pos : 0 < F 1 := by
    have hnorm_sq : ∫ x in Set.Icc (0 : ℝ) 1, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
      have hinner : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
        simp
      have hre := congrArg Complex.re hinner
      simp only [Complex.ofReal_re] at hre
      rw [L2.inner_def] at hre
      rw [← hre]
      have h1 : (∫ x, ⟪f x, f x⟫_ℂ ∂μ).re = ∫ x, (⟪f x, f x⟫_ℂ).re ∂μ :=
        (integral_re (𝕜 := ℂ) (L2.integrable_inner (𝕜 := ℂ) f f)).symm
      rw [h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [← Complex.ofReal_pow]
    rw [hF_one_eq, hnorm_sq]
    exact pow_pos (norm_pos_iff.mpr hf_ne) 2
  have hivt : ∀ r : ℝ, 0 < r → r < 1 → ∃ t ∈ Set.Icc (0 : ℝ) 1, F t = r * F 1 := by
    intro r hr0 hr1
    have hmem : r * F 1 ∈ Set.Icc (F 0) (F 1) := by
      rw [hF_zero]; constructor <;> nlinarith
    exact intermediate_value_Icc (zero_le_one' ℝ) hF_cont.continuousOn hmem
  obtain ⟨a, ha_mem, hFa⟩ := hivt (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨b, hb_mem, hFb⟩ := hivt (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨c, hc_mem, hFc⟩ := hivt (3 / 4) (by norm_num) (by norm_num)
  have ha_pos : 0 < a := by
    by_contra hle; push Not at hle
    have : a = 0 := le_antisymm hle ha_mem.1
    rw [this, hF_zero] at hFa; linarith
  have hab : a < b := by
    by_contra hle; push Not at hle
    have := hF_mono hb_mem ha_mem hle; linarith
  have hbc : b < c := by
    by_contra hle; push Not at hle
    have := hF_mono hc_mem hb_mem hle; linarith
  have hc_lt : c < 1 := by
    by_contra hle; push Not at hle
    have : c = 1 := le_antisymm hc_mem.2 hle
    rw [this] at hFc; linarith
  have hF_sub : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → u ≤ v →
      ∫ x in Set.Ioc u v, ‖f x‖ ^ 2 = F v - F u := by
    intro u v hu hv huv
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_int.intervalIntegrable (a := 0) (b := u))
      (hg_int.intervalIntegrable (a := u) (b := v))
    have hdiff : ∫ x in u..v, g x = F v - F u := by dsimp [F]; linarith
    rw [← hdiff, intervalIntegral.integral_of_le huv]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hu.1 hx.1.le, le_trans hx.2 hv.2⟩
    simp [g, hx_Icc]
  -- Define restriction CLM onto Ioc c 1
  let μc : Measure ℝ := volume.restrict (Set.Ioc c 1)
  have hμc_le : μc ≤ μ := Measure.restrict_mono (s := Set.Ioc c 1) (s' := Set.Icc 0 1)
    (fun x hx => ⟨le_trans (le_trans ha_pos.le (le_trans hab.le hbc.le)) hx.1.le, hx.2⟩) le_rfl
  let resFun : V → Lp ℂ 2 μc := fun h => ((Lp.memLp h).mono_measure hμc_le).toLp h
  have res_coeFn : ∀ h : V, (resFun h : ℝ → ℂ) =ᵐ[μc] h := fun h =>
    ((Lp.memLp h).mono_measure hμc_le).coeFn_toLp
  let resCLM : V →L[ℂ] Lp ℂ 2 μc :=
    LinearMap.mkContinuous
      { toFun := resFun
        map_add' := fun h1 h2 => by
          apply Lp.ext
          filter_upwards [res_coeFn (h1 + h2), Lp.coeFn_add (resFun h1) (resFun h2),
            res_coeFn h1, res_coeFn h2, ae_mono hμc_le (Lp.coeFn_add h1 h2)] with x hx1 hx2 hx3 hx4 hx5
          rw [hx1, hx2, Pi.add_apply, hx3, hx4, hx5, Pi.add_apply]
        map_smul' := fun k h => by
          apply Lp.ext
          filter_upwards [res_coeFn (k • h), Lp.coeFn_smul k (resFun h),
            res_coeFn h, ae_mono hμc_le (Lp.coeFn_smul k h)] with x hx1 hx2 hx3 hx4
          simp [hx1, hx2, hx3, hx4] }
      1 (fun h => by
        rw [one_mul, Lp.norm_def, Lp.norm_def]
        change (eLpNorm (resFun h : ℝ → ℂ) 2 μc).toReal ≤ (eLpNorm (h : ℝ → ℂ) 2 μ).toReal
        rw [eLpNorm_congr_ae (res_coeFn h)]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top h) (eLpNorm_mono_measure _ hμc_le))
  let U : Submodule ℂ V := W i ⊓ LinearMap.ker resCLM.toLinearMap
  have resCLM_coeFn : ∀ h : V, (resCLM h : ℝ → ℂ) =ᵐ[μc] h := res_coeFn
  have hU_closed : IsClosed (U : Set V) :=
    hWsub.1.inter (isClosed_singleton.preimage resCLM.continuous)
  have hU_inv : ∀ g : G, ∀ h ∈ U, ρ g h ∈ U := by
    intro g h hh
    refine ⟨hWsub.2 g h hh.1, ?_⟩
    change resCLM (ρ g h) = 0
    have hres0 : (h : ℝ → ℂ) =ᵐ[μc] 0 := by
      have : resCLM h = 0 := hh.2
      filter_upwards [resCLM_coeFn h, (Lp.ext_iff.mp this), Lp.coeFn_zero ℂ 2 μc] with x hx1 hx2 hx3
      rw [← hx1, hx2, hx3]
    apply Lp.ext
    filter_upwards [resCLM_coeFn (ρ g h),
      ae_mono hμc_le (mulCLM_coeFn (fourier (T := (1 : ℝ)) (Multiplicative.toAdd g)) h),
      hres0, Lp.coeFn_zero ℂ 2 μc] with x hx1 hx2 hx3 hx4
    rw [hx1]
    change (mulCLM (fourier (T := (1 : ℝ)) (Multiplicative.toAdd g)) h : ℝ → ℂ) x = _
    rw [hx2, hx3, hx4, Pi.zero_apply, mul_zero]
  have hU_ne_W : U ≠ W i := by
    intro heq
    have hfU : f ∈ U := heq ▸ hfW
    have hf0 : resCLM f = 0 := hfU.2
    have hfae : (f : ℝ → ℂ) =ᵐ[μc] 0 := by
      filter_upwards [resCLM_coeFn f, (Lp.ext_iff.mp hf0), Lp.coeFn_zero ℂ 2 μc] with x hx1 hx2 hx3
      rw [← hx1, hx2, hx3]
    have hint0 : ∫ x in Set.Ioc c 1, ‖f x‖ ^ 2 = 0 := by
      change ∫ x, ‖f x‖ ^ 2 ∂μc = 0
      calc ∫ x, ‖f x‖ ^ 2 ∂μc = ∫ x, (0 : ℝ) ∂μc :=
            integral_congr_ae (hfae.mono fun x hx => by simp [hx])
        _ = 0 := by simp
    have hpos := hF_sub c 1 hc_mem ⟨zero_le_one, le_rfl⟩ hc_lt.le
    linarith
  -- Build trapezoid φ : C(AddCircle 1, ℂ) supported in (0, c), equal to 1 on [a, b]
  let ψ : ℝ → ℂ := fun x =>
    ((max (0 : ℝ) (min 1 (min (x / a) ((c - x) / (c - b)))) : ℝ) : ℂ)
  have hψ_cont : Continuous ψ := by
    fun_prop
  have hψ_zero : ψ 0 = 0 := by
    simp [ψ, zero_div]
  have hψ_one : ψ 1 = 0 := by
    have hneg : (c - 1) / (c - b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hmin1 : min (1 / a) ((c - 1) / (c - b)) = (c - 1) / (c - b) :=
      min_eq_right (le_trans hneg (by positivity))
    have hmin2 : min (1 : ℝ) ((c - 1) / (c - b)) = (c - 1) / (c - b) :=
      min_eq_right (le_trans hneg zero_le_one)
    simp only [ψ, hmin1, hmin2, max_eq_left hneg, Complex.ofReal_zero]
  let φ : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 ψ,
      AddCircle.liftIco_continuous (by simpa using hψ_zero.trans hψ_one.symm)
        hψ_cont.continuousOn⟩
  have hφ_eval : ∀ x : ℝ, x ∈ Set.Ico (0 : ℝ) 1 → φ (x : AddCircle (1 : ℝ)) = ψ x := fun x hx => by
    change AddCircle.liftIco (1 : ℝ) 0 ψ (x : AddCircle (1 : ℝ)) = ψ x
    exact AddCircle.liftIco_zero_coe_apply (by simpa using hx)
  -- Show mulCLM φ f ∈ W i via span_fourier_closure_eq_top
  have hφf_W : mulCLM φ f ∈ W i := by
    let S : Submodule ℂ C(AddCircle (1 : ℝ), ℂ) :=
      { carrier := {χ | mulCLM χ f ∈ W i}
        zero_mem' := by
          change mulCLM 0 f ∈ W i
          have : mulCLM 0 f = 0 := by
            apply Lp.ext
            filter_upwards [mulCLM_coeFn 0 f, Lp.coeFn_zero ℂ 2 μ] with x hx1 hx2
            rw [hx1, ContinuousMap.zero_apply, zero_mul, hx2, Pi.zero_apply]
          rw [this]; exact (W i).zero_mem
        add_mem' := fun h1 h2 => by
          change mulCLM (_ + _) f ∈ W i
          rw [mulCLM_add_left]
          exact (W i).add_mem h1 h2
        smul_mem' := fun k _ h1 => by
          change mulCLM (k • _) f ∈ W i
          rw [mulCLM_smul_left]
          exact (W i).smul_mem k h1 }
    have hS_closed : IsClosed (S : Set C(AddCircle (1 : ℝ), ℂ)) := by
      refine hWsub.1.preimage ?_
      rw [Metric.continuous_iff]
      intro χ ε hε
      refine ⟨ε / (‖f‖ + 1), div_pos hε (by positivity), fun χ' hdist => ?_⟩
      rw [dist_eq_norm] at hdist ⊢
      have hsub : mulCLM χ' f - mulCLM χ f = mulCLM (χ' - χ) f := by
        have := mulCLM_add_left (χ' - χ) χ f
        simp only [sub_add_cancel] at this
        exact (eq_sub_of_add_eq this.symm).symm
      rw [hsub]
      calc ‖mulCLM (χ' - χ) f‖ ≤ ‖χ' - χ‖ * ‖f‖ := norm_mulCFun_le _ _
        _ ≤ ‖χ' - χ‖ * (‖f‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (‖f‖ + 1)) * (‖f‖ + 1) :=
            mul_lt_mul_of_pos_right hdist (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have hspan_le : Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) ≤ S := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      change mulCLM (fourier (T := (1 : ℝ)) n) f ∈ W i
      exact hWsub.2 (Multiplicative.ofAdd n) f hfW
    have htop_le : (⊤ : Submodule ℂ C(AddCircle (1 : ℝ), ℂ)) ≤ S := by
      rw [← span_fourier_closure_eq_top (T := (1 : ℝ))]
      exact Submodule.topologicalClosure_minimal _ hspan_le hS_closed
    exact htop_le trivial
  have hφf_ker : mulCLM φ f ∈ LinearMap.ker resCLM.toLinearMap := by
    change resCLM (mulCLM φ f) = 0
    apply Lp.ext
    filter_upwards [resCLM_coeFn (mulCLM φ f),
      ae_mono hμc_le (mulCLM_coeFn φ f),
      ae_restrict_mem measurableSet_Ioc,
      Lp.coeFn_zero ℂ 2 μc] with x hx1 hx2 hx_mem hx4
    rw [hx1, hx2, hx4, Pi.zero_apply]
    by_cases hx1' : x = 1
    · subst hx1'
      have h10 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
        have := AddCircle.coe_add_period (1 : ℝ) 0
        rwa [zero_add] at this
      rw [h10, hφ_eval 0 ⟨le_rfl, zero_lt_one⟩, hψ_zero, zero_mul]
    · have hx_Ico : x ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨le_trans (le_trans ha_pos.le (le_trans hab.le hbc.le)) hx_mem.1.le,
         lt_of_le_of_ne hx_mem.2 hx1'⟩
      rw [hφ_eval x hx_Ico]
      have hneg : (c - x) / (c - b) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hx_mem.1]) (by linarith)
      have hmin1 : min (x / a) ((c - x) / (c - b)) = (c - x) / (c - b) :=
        min_eq_right (le_trans hneg (div_nonneg hx_Ico.1 ha_pos.le))
      have hmin2 : min (1 : ℝ) ((c - x) / (c - b)) = (c - x) / (c - b) :=
        min_eq_right (le_trans hneg zero_le_one)
      simp only [ψ, hmin1, hmin2, max_eq_left hneg, Complex.ofReal_zero, zero_mul]
  have hU_ne_bot : U ≠ ⊥ := by
    intro heq
    have hmem : mulCLM φ f ∈ U := ⟨hφf_W, hφf_ker⟩
    rw [heq] at hmem
    have hzero : mulCLM φ f = 0 := by simpa using hmem
    let μab : Measure ℝ := volume.restrict (Set.Ioc a b)
    have hμab_le : μab ≤ μ := Measure.restrict_mono (s := Set.Ioc a b) (s' := Set.Icc 0 1)
      (fun x hx => ⟨le_trans ha_pos.le hx.1.le, le_trans hx.2 (le_trans hbc.le hc_lt.le)⟩) le_rfl
    have hfae : (f : ℝ → ℂ) =ᵐ[μab] 0 := by
      filter_upwards [ae_mono hμab_le (mulCLM_coeFn φ f),
        ae_mono hμab_le (Lp.ext_iff.mp hzero),
        ae_mono hμab_le (Lp.coeFn_zero ℂ 2 μ),
        ae_restrict_mem measurableSet_Ioc] with x hx1 hx2 hx3 hx_mem
      have hx_Ico : x ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨le_trans ha_pos.le hx_mem.1.le, lt_of_le_of_lt hx_mem.2 (lt_trans hbc hc_lt)⟩
      have h1 : (1 : ℝ) ≤ x / a := (one_le_div ha_pos).mpr hx_mem.1.le
      have h2 : (1 : ℝ) ≤ (c - x) / (c - b) :=
        (one_le_div (by linarith)).mpr (by linarith [hx_mem.2])
      have hψ1 : ψ x = 1 := by
        simp [ψ, le_min h1 h2]
      have hmul0 : φ (x : AddCircle (1 : ℝ)) * f x = 0 := by
        rw [← hx1, hx2, hx3, Pi.zero_apply]
      rw [hφ_eval x hx_Ico, hψ1, one_mul] at hmul0
      exact hmul0
    have hint0 : ∫ x in Set.Ioc a b, ‖f x‖ ^ 2 = 0 := by
      change ∫ x, ‖f x‖ ^ 2 ∂μab = 0
      calc ∫ x, ‖f x‖ ^ 2 ∂μab = ∫ x, (0 : ℝ) ∂μab :=
            integral_congr_ae (hfae.mono fun x hx => by simp [hx])
        _ = 0 := by simp
    have hpos := hF_sub a b ha_mem hb_mem hab.le
    linarith
  rcases hWmin U ⟨hU_closed, hU_inv⟩ inf_le_left with hbot | hW
  · exact hU_ne_bot hbot
  · exact hU_ne_W hW

end OMA.P_mo_405127_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405127_c2.main) := by
  intro h
  have hiff := h OMA.P_mo_405127_c2.G OMA.P_mo_405127_c2.V OMA.P_mo_405127_c2.ρ
    OMA.P_mo_405127_c2.not_finDim OMA.P_mo_405127_c2.ρ_continuous
  exact OMA.P_mo_405127_c2.not_isSumOfTopIrreducibles (hiff.mpr OMA.P_mo_405127_c2.hasTopComplements)
