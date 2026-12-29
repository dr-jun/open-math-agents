import OMAStatements.S_mo_209075_c2

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace OMA.P_mo_209075_c2

open OMA.S_mo_209075_c2

/-- Pathwise variation-of-constants formula for the Ornstein-Uhlenbeck integral equation. -/
private lemma pathwise_voc {θ σ : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {w x : ℝ≥0 → ℝ} (hw : Continuous w) (hx : Continuous x)
    (heq : ∀ t : ℝ≥0,
      x t = x 0 + (∫ s in (0 : ℝ)..t, θ * (f s - x s.toNNReal)) + σ * w t)
    (t : ℝ≥0) :
    x t = Real.exp (-θ * t) * x 0
      + (∫ s in (0 : ℝ)..t, θ * Real.exp (-θ * (t - s)) * f s)
      + σ * w t
      - θ * σ * (∫ s in (0 : ℝ)..t, Real.exp (-θ * (t - s)) * w s.toNNReal) := by
  let wr : ℝ → ℝ := fun s => w s.toNNReal
  let xr : ℝ → ℝ := fun s => x s.toNNReal
  let g : ℝ → ℝ := fun s => θ * (f s - xr s)
  have hwr : Continuous wr := hw.comp continuous_real_toNNReal
  have hxr : Continuous xr := hx.comp continuous_real_toNNReal
  have hg : Continuous g := continuous_const.mul (hf.sub hxr)
  let Y : ℝ → ℝ := fun s => x 0 + ∫ u in (0 : ℝ)..s, g u
  have hY_eq : ∀ s : ℝ, 0 ≤ s → Y s = xr s - σ * wr s := by
    intro s hs
    have h := heq s.toNNReal
    simp only [Real.coe_toNNReal s hs] at h
    dsimp [Y, xr, wr, g]
    linarith
  have hY_deriv : ∀ s : ℝ, HasDerivAt Y (g s) s := by
    intro s
    have hi : HasDerivAt (fun u => ∫ v in (0 : ℝ)..u, g v) (g s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hg.intervalIntegrable 0 s)
        (hg.stronglyMeasurableAtFilter volume (𝓝 s))
        hg.continuousAt
    exact ((hasDerivAt_const s (x 0)).add hi).congr_deriv (zero_add _)
  let Z : ℝ → ℝ := fun s => Real.exp (θ * s) * Y s
  have hZ_deriv : ∀ s : ℝ,
      HasDerivAt Z (θ * Real.exp (θ * s) * Y s + Real.exp (θ * s) * g s) s := by
    intro s
    have he : HasDerivAt (fun u => Real.exp (θ * u)) (Real.exp (θ * s) * θ) s :=
      ((hasDerivAt_id s).const_mul θ |>.congr_deriv (by ring)).exp
    exact (he.mul (hY_deriv s)).congr_deriv (by ring)
  have hZ_cont : Continuous (fun s => θ * Real.exp (θ * s) * Y s + Real.exp (θ * s) * g s) := by
    have hYc : Continuous Y := continuous_iff_continuousAt.mpr fun s => (hY_deriv s).continuousAt
    fun_prop
  have hftc : ∫ s in (0 : ℝ)..t,
      (θ * Real.exp (θ * s) * Y s + Real.exp (θ * s) * g s) = Z t - Z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hZ_deriv s)
      (hZ_cont.intervalIntegrable 0 t)
  have hcongr :
      ∫ s in (0 : ℝ)..t, (θ * Real.exp (θ * s) * Y s + Real.exp (θ * s) * g s) =
      ∫ s in (0 : ℝ)..t, θ * Real.exp (θ * s) * (f s - σ * wr s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le t.coe_nonneg] at hs
    dsimp only
    rw [hY_eq s hs.1]
    dsimp [g]
    ring
  have hZ0 : Z 0 = x 0 := by
    simp [Z, Y]
  have hZt : Z t = Real.exp (θ * t) * (x t - σ * w t) := by
    dsimp [Z]
    rw [hY_eq t t.coe_nonneg]
    simp [xr, wr]
  have hmain : Real.exp (θ * t) * (x t - σ * w t) - x 0 =
      ∫ s in (0 : ℝ)..t, θ * Real.exp (θ * s) * (f s - σ * wr s) := by
    linarith [hftc, hcongr, hZ0, hZt]
  have hmul : x t - σ * w t = Real.exp (-θ * t) * x 0 +
      ∫ s in (0 : ℝ)..t, θ * Real.exp (-θ * (t - s)) * (f s - σ * wr s) := by
    have h1 : x t - σ * w t = Real.exp (-θ * t) *
        (x 0 + ∫ s in (0 : ℝ)..t, θ * Real.exp (θ * s) * (f s - σ * wr s)) := by
      have hexp : Real.exp (-θ * t) * Real.exp (θ * t) = 1 := by
        rw [← Real.exp_add]; simp
      calc x t - σ * w t
          = Real.exp (-θ * t) * (Real.exp (θ * t) * (x t - σ * w t)) := by
              rw [← mul_assoc, hexp, one_mul]
        _ = Real.exp (-θ * t) *
              (x 0 + ∫ s in (0 : ℝ)..t, θ * Real.exp (θ * s) * (f s - σ * wr s)) := by
              rw [← hmain]; ring
    rw [h1, mul_add, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    have hexp : Real.exp (-θ * t) * Real.exp (θ * s) = Real.exp (-θ * (t - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-θ * t) * (θ * Real.exp (θ * s) * (f s - σ * wr s))
        = θ * (Real.exp (-θ * t) * Real.exp (θ * s)) * (f s - σ * wr s) := by ring
      _ = θ * Real.exp (-θ * (t - s)) * (f s - σ * wr s) := by rw [hexp]
  have hi_f : IntervalIntegrable (fun s => θ * Real.exp (-θ * (t - s)) * f s) volume 0 t :=
    (by fun_prop : Continuous _).intervalIntegrable 0 t
  have hi_w : IntervalIntegrable (fun s => θ * σ * (Real.exp (-θ * (t - s)) * wr s)) volume 0 t :=
    (by fun_prop : Continuous _).intervalIntegrable 0 t
  have hsplit : ∫ s in (0 : ℝ)..t, θ * Real.exp (-θ * (t - s)) * (f s - σ * wr s) =
      (∫ s in (0 : ℝ)..t, θ * Real.exp (-θ * (t - s)) * f s) -
      θ * σ * (∫ s in (0 : ℝ)..t, Real.exp (-θ * (t - s)) * wr s) := by
    have : (fun s => θ * Real.exp (-θ * (t - s)) * (f s - σ * wr s)) =
        fun s => θ * Real.exp (-θ * (t - s)) * f s -
          θ * σ * (Real.exp (-θ * (t - s)) * wr s) := by
      ext s; ring
    rw [this, intervalIntegral.integral_sub hi_f hi_w, intervalIntegral.integral_const_mul]
  linarith [hmul, hsplit]

/-- Joint a.e.-strong measurability of `(s, ω) ↦ W s.toNNReal ω` on `Ioc 0 t × Ω`. -/
private lemma aestronglyMeasurable_brownian_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (t : ℝ≥0) :
    AEStronglyMeasurable (fun p : ℝ × Ω => W p.1.toNNReal p.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) t)).prod P) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) t)
  let app : ℕ → ℝ × Ω → ℝ := fun n p =>
    W (((Nat.floor (p.1 * (n + 1 : ℕ)) : ℝ) / (n + 1 : ℕ)).toNNReal) p.2
  have hmeas_app : ∀ n : ℕ, AEStronglyMeasurable (app n) (μ.prod P) := by
    intro n
    let K : ℕ := Nat.floor ((t : ℝ) * (n + 1 : ℕ)) + 1
    let g : ℝ × Ω → ℝ := fun p =>
      ∑ k ∈ Finset.range K,
        (Set.indicator {s : ℝ | Nat.floor (s * (n + 1 : ℕ)) = k} (fun _ => (1 : ℝ)) p.1) *
          W (((k : ℝ) / (n + 1 : ℕ)).toNNReal) p.2
    have hg_meas : AEStronglyMeasurable g (μ.prod P) := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
      have hs_set : MeasurableSet {s : ℝ | Nat.floor (s * (n + 1 : ℕ)) = k} :=
        (measurable_id.mul_const _).nat_floor (measurableSet_singleton k)
      have h1 : AEStronglyMeasurable
          (fun p : ℝ × Ω =>
            Set.indicator {s : ℝ | Nat.floor (s * (n + 1 : ℕ)) = k} (fun _ => (1 : ℝ)) p.1)
          (μ.prod P) :=
        (aestronglyMeasurable_const.indicator hs_set).comp_fst
      have h2 : AEStronglyMeasurable
          (fun p : ℝ × Ω => W (((k : ℝ) / (n + 1 : ℕ)).toNNReal) p.2)
          (μ.prod P) :=
        (hW.aemeasurable (((k : ℝ) / (n + 1 : ℕ)).toNNReal)).aestronglyMeasurable.comp_snd
      exact h1.mul h2
    refine hg_meas.congr ?_
    have hIoc : ∀ᵐ p : ℝ × Ω ∂(μ.prod P), p.1 ∈ Set.Ioc (0 : ℝ) t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hIoc] with p hp
    have hlt : Nat.floor (p.1 * (n + 1 : ℕ)) < K := by
      refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
      exact mul_le_mul_of_nonneg_right hp.2 (Nat.cast_nonneg _)
    dsimp [g, app]
    rw [Finset.sum_eq_single (Nat.floor (p.1 * (n + 1 : ℕ)))]
    · simp [Set.indicator_of_mem]
    · intro k _ hk
      have hne : Nat.floor (p.1 * (n + 1 : ℕ)) ≠ k := Ne.symm hk
      rw [Set.indicator_of_notMem (by simpa using hne), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hlt) hmem
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_app ?_
  have hcont_ae : ∀ᵐ p : ℝ × Ω ∂(μ.prod P), Continuous (W · p.2) :=
    Measure.quasiMeasurePreserving_snd.ae hW.cont
  have hIoc : ∀ᵐ p : ℝ × Ω ∂(μ.prod P), p.1 ∈ Set.Ioc (0 : ℝ) t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hcont_ae, hIoc] with p hcp hp
  have htend_r : Tendsto (fun n : ℕ => (Nat.floor (p.1 * (n + 1 : ℕ)) : ℝ) / (n + 1 : ℕ))
      atTop (𝓝 p.1) := by
    have hlow : ∀ n : ℕ, p.1 - (1 : ℝ) / (n + 1 : ℕ) ≤
        (Nat.floor (p.1 * (n + 1 : ℕ)) : ℝ) / (n + 1 : ℕ) := by
      intro n
      have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hfl : p.1 * (n + 1 : ℕ) - 1 ≤ (Nat.floor (p.1 * (n + 1 : ℕ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (p.1 * (n + 1 : ℕ))]
      rw [le_div_iff₀ hpos]
      calc (p.1 - 1 / (n + 1 : ℕ)) * (n + 1 : ℕ)
          = p.1 * (n + 1 : ℕ) - 1 := by field_simp
        _ ≤ (Nat.floor (p.1 * (n + 1 : ℕ)) : ℝ) := hfl
    have hhigh : ∀ n : ℕ,
        (Nat.floor (p.1 * (n + 1 : ℕ)) : ℝ) / (n + 1 : ℕ) ≤ p.1 := by
      intro n
      have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      rw [div_le_iff₀ hpos]
      exact Nat.floor_le (mul_nonneg hp.1.le hpos.le)
    have ht0 : Tendsto (fun n : ℕ => p.1 - (1 : ℝ) / (n + 1 : ℕ)) atTop (𝓝 p.1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht0 tendsto_const_nhds hlow hhigh
  have htend_nn : Tendsto
      (fun n : ℕ => ((Nat.floor (p.1 * (n + 1 : ℕ)) : ℝ) / (n + 1 : ℕ)).toNNReal)
      atTop (𝓝 p.1.toNNReal) :=
    (continuous_real_toNNReal.tendsto p.1).comp htend_r
  exact (hcp.tendsto p.1.toNNReal).comp htend_nn

/-- Integrability and zero mean of the weighted Brownian integral. -/
private lemma brownian_conv_integrable_and_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {θ : ℝ} (hθ : 0 < θ) (t : ℝ≥0) :
    Integrable (fun ω => ∫ s in (0 : ℝ)..t, Real.exp (-θ * (t - s)) * W s.toNNReal ω) P ∧
    (∫ ω, (∫ s in (0 : ℝ)..t, Real.exp (-θ * (t - s)) * W s.toNNReal ω) ∂P) = 0 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) t)
  let F : ℝ × Ω → ℝ := fun p => Real.exp (-θ * (t - p.1)) * W p.1.toNNReal p.2
  have hrew : ∀ ω, (∫ s in (0 : ℝ)..t, Real.exp (-θ * (t - s)) * W s.toNNReal ω) =
      ∫ s, F (s, ω) ∂μ := fun ω =>
    intervalIntegral.integral_of_le t.coe_nonneg
  simp_rw [hrew]
  have hF_meas : AEStronglyMeasurable F (μ.prod P) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × Ω => Real.exp (-θ * (t - p.1))) (μ.prod P) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).aestronglyMeasurable.comp_fst
    exact h1.mul (aestronglyMeasurable_brownian_prod hW t)
  have hF_int_each : ∀ s : ℝ, Integrable (fun ω => F (s, ω)) P := fun s =>
    (hW.integrable_eval s.toNNReal).const_mul (Real.exp (-θ * (t - s)))
  have hsq_eq : ∀ r : ℝ≥0, ∫ ω, (W r ω) ^ 2 ∂P = r := by
    intro r
    have hmem : MemLp (W r) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
    have hv1 : variance (W r) P = ∫ ω, (W r ω - P[W r]) ^ 2 ∂P :=
      variance_eq_integral hmem.aemeasurable
    have hv2 : variance (W r) P = (r : ℝ) := by
      rw [(hW.hasLaw_eval r).variance_eq, variance_id_gaussianReal]
    rw [hW.integral_eval r] at hv1
    simpa [hv2] using hv1.symm
  have hbound_int : Integrable (fun s => ∫ ω, ‖F (s, ω)‖ ∂P) μ := by
    have hm : AEStronglyMeasurable (fun s => ∫ ω, ‖F (s, ω)‖ ∂P) μ :=
      hF_meas.norm.integral_prod_right'
    have hfin : IsFiniteMeasure μ := by
      refine ⟨by simp [μ]⟩
    refine (integrable_const (1 + (t : ℝ))).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hexp_le : Real.exp (-θ * (t - s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hs.2]
    have hpt : ∀ ω, ‖F (s, ω)‖ ≤ 1 + (W s.toNNReal ω) ^ 2 := by
      intro ω
      dsimp [F]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have habs : |W s.toNNReal ω| ≤ 1 + (W s.toNNReal ω) ^ 2 := by
        nlinarith [sq_nonneg (|W s.toNNReal ω| - 1), sq_abs (W s.toNNReal ω)]
      calc Real.exp (-θ * (t - s)) * |W s.toNNReal ω|
          ≤ 1 * |W s.toNNReal ω| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
        _ = |W s.toNNReal ω| := one_mul _
        _ ≤ 1 + (W s.toNNReal ω) ^ 2 := habs
    have hWsq_int : Integrable (fun ω => (W s.toNNReal ω) ^ 2) P :=
      (hW.isGaussianProcess.hasGaussianLaw_eval s.toNNReal).memLp_two.integrable_sq
    calc ∫ ω, ‖F (s, ω)‖ ∂P
        ≤ ∫ ω, (1 + (W s.toNNReal ω) ^ 2) ∂P :=
          integral_mono (hF_int_each s).norm ((integrable_const 1).add hWsq_int) hpt
      _ = 1 + ∫ ω, (W s.toNNReal ω) ^ 2 ∂P := by
          rw [integral_add (integrable_const 1) hWsq_int, integral_const]; simp
      _ = 1 + (s.toNNReal : ℝ) := by rw [hsq_eq]
      _ = 1 + s := by rw [Real.coe_toNNReal s hs.1.le]
      _ ≤ 1 + t := by linarith [hs.2]
  have hF_prod_int : Integrable F (μ.prod P) :=
    (integrable_prod_iff hF_meas).mpr ⟨ae_of_all _ hF_int_each, hbound_int⟩
  refine ⟨hF_prod_int.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := fun s ω => F (s, ω)) hF_prod_int]
  simp only [F, integral_const_mul, hW.integral_eval, mul_zero, integral_zero]

/-- Continuous periodic functions are globally bounded. -/
private lemma periodic_bounded {τ : ℝ} {f : ℝ → ℝ} (hτ : 0 < τ)
    (hf : Continuous f) (hfp : Function.Periodic f τ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M := by
  have hne : (Set.Icc (0 : ℝ) τ).Nonempty := ⟨0, le_rfl, hτ.le⟩
  obtain ⟨x0, _, hx0⟩ := isCompact_Icc.exists_isMaxOn hne hf.abs.continuousOn
  refine ⟨|f x0|, abs_nonneg _, fun x => ?_⟩
  let k : ℤ := Int.floor (x / τ)
  let r : ℝ := x - k * τ
  have hr_mem : r ∈ Set.Icc (0 : ℝ) τ := by
    constructor
    · have : (k : ℝ) ≤ x / τ := Int.floor_le (x / τ)
      have := (le_div_iff₀ hτ).mp this
      dsimp [r]; linarith
    · have : x / τ < (k : ℝ) + 1 := Int.lt_floor_add_one (x / τ)
      have := (div_lt_iff₀ hτ).mp this
      dsimp [r]; linarith
  have hfx : f x = f r := by
    have : x = r + k * τ := by dsimp [r]; ring
    rw [this]
    simpa [zsmul_eq_mul] using hfp.int_mul k r
  rw [hfx]
  exact hx0 hr_mem

/-- Convergence of the deterministic convolution term to `periodicMean θ τ f t`. -/
private lemma det_conv_sub_periodicMean_tendsto {θ τ : ℝ} {f : ℝ → ℝ}
    (hθ : 0 < θ) (hτ : 0 < τ) (hf : Continuous f) (hfp : Function.Periodic f τ) :
    Tendsto (fun t : ℝ≥0 =>
      (∫ s in (0 : ℝ)..t, θ * Real.exp (-θ * (t - s)) * f s) - periodicMean θ τ f t)
      atTop (𝓝 0) := by
  let a : ℝ := Real.exp (-θ * τ)
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt
  obtain ⟨M, hM0, hM⟩ := periodic_bounded hτ hf hfp
  have hbound : ∀ t : ℝ≥0,
      |(∫ s in (0 : ℝ)..t, θ * Real.exp (-θ * (t - s)) * f s) - periodicMean θ τ f t| ≤
      2 * M * Real.exp (θ * τ) * Real.exp (-θ * t) := by
    intro t
    let g : ℝ → ℝ := fun u => θ * Real.exp (-θ * u) * f (t - u)
    have hg_cont : Continuous g := by fun_prop
    have hcomp : (∫ s in (0 : ℝ)..t, θ * Real.exp (-θ * (t - s)) * f s) =
        ∫ u in (0 : ℝ)..t, g u := by
      have h := intervalIntegral.integral_comp_sub_left g (t : ℝ) (a := 0) (b := t)
      simp only [sub_self, sub_zero] at h
      rw [← h]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp [g]
      ring_nf
    let n : ℕ := Nat.floor ((t : ℝ) / τ)
    have hnt_le : (n : ℝ) * τ ≤ t := (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg t.coe_nonneg hτ.le))
    have ht_lt : (t : ℝ) < ((n : ℝ) + 1) * τ := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)
    have hsplit : ∫ u in (0 : ℝ)..t, g u =
        (∑ k ∈ Finset.range n, ∫ u in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), g u) +
        ∫ u in ((n : ℝ) * τ)..t, g u := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) 0 ((n : ℝ) * τ))
        (hg_cont.intervalIntegrable (μ := volume) ((n : ℝ) * τ) t)
      have h2 := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ => (k : ℝ) * τ) (n := n)
        (fun k _ => hg_cont.intervalIntegrable (μ := volume) _ _)
      simp only [Nat.cast_zero, zero_mul] at h2
      linarith
    have hper_int : ∀ k : ℕ,
        ∫ u in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), g u =
        a ^ k * (∫ v in (0 : ℝ)..τ, θ * Real.exp (-θ * v) * f (t - v)) := by
      intro k
      have hshift := intervalIntegral.integral_comp_add_right g ((k : ℝ) * τ) (a := 0) (b := τ)
      simp only [zero_add] at hshift
      have hup : τ + (k : ℝ) * τ = ((k + 1 : ℕ) : ℝ) * τ := by push_cast; ring
      rw [hup] at hshift
      rw [← hshift, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v _
      dsimp [g]
      have hfk : f ((t : ℝ) - (v + (k : ℝ) * τ)) = f ((t : ℝ) - v) := by
        have harg : (t : ℝ) - (v + (k : ℝ) * τ) = (t : ℝ) - v + (-(k : ℤ) : ℝ) * τ := by
          push_cast; ring
        rw [harg]
        simpa [zsmul_eq_mul] using hfp.int_mul (-(k : ℤ)) ((t : ℝ) - v)
      have hexp : Real.exp (-θ * (v + (k : ℝ) * τ)) = a ^ k * Real.exp (-θ * v) := by
        dsimp [a]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      rw [hfk, hexp]; ring
    have hsum : ∑ k ∈ Finset.range n, ∫ u in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), g u =
        (1 - a ^ n) * periodicMean θ τ f t := by
      simp_rw [hper_int, ← Finset.sum_mul, geom_sum_eq ha_lt.ne]
      let Q : ℝ := ∫ v in (0 : ℝ)..τ, Real.exp (-θ * v) * f (t - v)
      have hconst : ∫ v in (0 : ℝ)..τ, θ * Real.exp (-θ * v) * f (t - v) = θ * Q := by
        dsimp [Q]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr; intro v _; ring
      change (a ^ n - 1) / (a - 1) * (∫ v in (0 : ℝ)..τ, θ * Real.exp (-θ * v) * f (t - v)) =
        (1 - a ^ n) * (θ / (1 - a) * Q)
      rw [hconst]
      have hne1 : 1 - a ≠ 0 := h1a_pos.ne'
      have hne2 : a - 1 ≠ 0 := sub_ne_zero.mpr ha_lt.ne
      field_simp [hne1, hne2]
      ring
    have hdiff : (∫ s in (0 : ℝ)..t, θ * Real.exp (-θ * (t - s)) * f s) - periodicMean θ τ f t =
        -(a ^ n * periodicMean θ τ f t) + ∫ u in ((n : ℝ) * τ)..t, g u := by
      rw [hcomp, hsplit, hsum]; ring
    have hexp_int : ∀ c d : ℝ, ∫ u in c..d, θ * Real.exp (-θ * u) =
        Real.exp (-θ * c) - Real.exp (-θ * d) := by
      intro c d
      have hd : ∀ u ∈ Set.uIcc c d,
          HasDerivAt (fun x => -Real.exp (-θ * x)) (θ * Real.exp (-θ * u)) u := by
        intro u _
        have hlin : HasDerivAt (fun x : ℝ => -θ * x) (-θ) u := by
          simpa using (hasDerivAt_id u).const_mul (-θ)
        exact hlin.exp.neg.congr_deriv (by ring)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable c d)
      linarith
    have hq_bound : |periodicMean θ τ f t| ≤ M := by
      dsimp [periodicMean]
      rw [abs_mul, abs_of_pos (div_pos hθ h1a_pos)]
      have hi_abs : |∫ u in (0 : ℝ)..τ, Real.exp (-θ * u) * f (t - u)| ≤
          ∫ u in (0 : ℝ)..τ, Real.exp (-θ * u) * M := by
        refine (intervalIntegral.abs_integral_le_integral_abs hτ.le).trans ?_
        apply intervalIntegral.integral_mono_on hτ.le
          ((by fun_prop : Continuous _).intervalIntegrable 0 τ)
          ((by fun_prop : Continuous _).intervalIntegrable 0 τ)
        intro u _
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hM _) (Real.exp_pos _).le
      have hval : ∫ u in (0 : ℝ)..τ, Real.exp (-θ * u) * M = M * (1 - a) / θ := by
        have := hexp_int 0 τ
        simp only [mul_zero, Real.exp_zero] at this
        have heq : (∫ u in (0 : ℝ)..τ, Real.exp (-θ * u) * M) =
            (M / θ) * ∫ u in (0 : ℝ)..τ, θ * Real.exp (-θ * u) := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr; intro u _
          have hθne : θ ≠ 0 := hθ.ne'
          field_simp
        rw [heq, this]; dsimp [a]; ring
      calc θ / (1 - Real.exp (-θ * τ)) * |∫ u in (0 : ℝ)..τ, Real.exp (-θ * u) * f (t - u)|
          ≤ θ / (1 - a) * (M * (1 - a) / θ) :=
            mul_le_mul_of_nonneg_left (hi_abs.trans_eq hval) (div_pos hθ h1a_pos).le
        _ = M := by
            have hθne : θ ≠ 0 := hθ.ne'
            have hane : 1 - a ≠ 0 := h1a_pos.ne'
            field_simp
    have hrem_bound : |∫ u in ((n : ℝ) * τ)..t, g u| ≤ M * a ^ n := by
      have hi1 : |∫ u in ((n : ℝ) * τ)..t, g u| ≤
          ∫ u in ((n : ℝ) * τ)..t, M * (θ * Real.exp (-θ * u)) := by
        refine (intervalIntegral.abs_integral_le_integral_abs hnt_le).trans ?_
        apply intervalIntegral.integral_mono_on hnt_le
          (hg_cont.abs.intervalIntegrable ((n : ℝ) * τ) t)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
        intro u _
        dsimp [g]
        rw [abs_mul, abs_mul, abs_of_pos hθ, abs_of_pos (Real.exp_pos _)]
        have := mul_le_mul_of_nonneg_left (hM ((t : ℝ) - u)) (mul_pos hθ (Real.exp_pos (-θ * u))).le
        linarith
      rw [intervalIntegral.integral_const_mul, hexp_int] at hi1
      have hpow : Real.exp (-θ * ((n : ℝ) * τ)) = a ^ n := by
        dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; ring
      have hpos : 0 ≤ Real.exp (-θ * (t : ℝ)) := (Real.exp_pos _).le
      calc |∫ u in ((n : ℝ) * τ)..t, g u|
          ≤ M * (a ^ n - Real.exp (-θ * t)) := by rwa [hpow] at hi1
        _ ≤ M * a ^ n := by nlinarith
    have han_le : a ^ n ≤ Real.exp (θ * τ) * Real.exp (-θ * t) := by
      rw [show a ^ n = Real.exp (-θ * ((n : ℝ) * τ)) by dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; ring,
          ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    rw [hdiff]
    calc |-(a ^ n * periodicMean θ τ f t) + ∫ u in ((n : ℝ) * τ)..t, g u|
        ≤ |-(a ^ n * periodicMean θ τ f t)| + |∫ u in ((n : ℝ) * τ)..t, g u| := abs_add_le _ _
      _ = a ^ n * |periodicMean θ τ f t| + |∫ u in ((n : ℝ) * τ)..t, g u| := by
          rw [abs_neg, abs_mul, abs_of_nonneg (pow_nonneg ha_pos.le _)]
      _ ≤ a ^ n * M + M * a ^ n :=
          add_le_add (mul_le_mul_of_nonneg_left hq_bound (pow_nonneg ha_pos.le _)) hrem_bound
      _ = 2 * M * a ^ n := by ring
      _ ≤ 2 * M * (Real.exp (θ * τ) * Real.exp (-θ * t)) :=
          mul_le_mul_of_nonneg_left han_le (by linarith)
      _ = 2 * M * Real.exp (θ * τ) * Real.exp (-θ * t) := by ring
  have ht0 : Tendsto (fun t : ℝ≥0 => 2 * M * Real.exp (θ * τ) * Real.exp (-θ * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ≥0 => -θ * (t : ℝ)) atTop atBot := by
      have : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
        NNReal.tendsto_coe_atTop.mpr tendsto_id
      exact this.const_mul_atTop_of_neg (neg_lt_zero.mpr hθ)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * M * Real.exp (θ * τ))
  exact squeeze_zero_norm hbound ht0

/-- Derivative of `periodicMean θ τ f`: `q'(t) = θ (f(t) - q(t))`. -/
private lemma hasDerivAt_periodicMean {θ τ : ℝ} {f : ℝ → ℝ}
    (hθ : 0 < θ) (hτ : 0 < τ) (hf : Continuous f) (hfp : Function.Periodic f τ) (t : ℝ) :
    HasDerivAt (periodicMean θ τ f) (θ * (f t - periodicMean θ τ f t)) t := by
  let h : ℝ → ℝ := fun v => Real.exp (θ * v) * f v
  have hh : Continuous h := by fun_prop
  let G : ℝ → ℝ := fun s => ∫ v in (0 : ℝ)..s, h v
  have hG : ∀ s : ℝ, HasDerivAt G (h s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right
      (hh.intervalIntegrable 0 s)
      (hh.stronglyMeasurableAtFilter volume (𝓝 s))
      hh.continuousAt
  let c : ℝ := θ / (1 - Real.exp (-θ * τ))
  have hq_eq : ∀ s : ℝ, periodicMean θ τ f s = c * (Real.exp (-θ * s) * (G s - G (s - τ))) := by
    intro s
    dsimp [periodicMean, c]
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun v => Real.exp (-θ * (s - v)) * f v) s (a := 0) (b := τ)
    simp only [sub_zero] at hcomp
    have h1 : ∫ u in (0 : ℝ)..τ, Real.exp (-θ * u) * f (s - u) =
        ∫ v in (s - τ)..s, Real.exp (-θ * (s - v)) * f v := by
      rw [← hcomp]
      apply intervalIntegral.integral_congr; intro u _; dsimp only; ring_nf
    rw [h1]
    have h2 : ∫ v in (s - τ)..s, Real.exp (-θ * (s - v)) * f v =
        Real.exp (-θ * s) * ∫ v in (s - τ)..s, h v := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro v _
      dsimp [h]
      have hexp : Real.exp (-θ * (s - v)) = Real.exp (-θ * s) * Real.exp (θ * v) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [h2]
    congr 1
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hh.intervalIntegrable (μ := volume) 0 (s - τ))
      (hh.intervalIntegrable (μ := volume) (s - τ) s)
    dsimp [G]
    linarith
  have hd_fun : HasDerivAt (fun s => c * (Real.exp (-θ * s) * (G s - G (s - τ))))
      (c * ((-θ * Real.exp (-θ * t)) * (G t - G (t - τ)) +
        Real.exp (-θ * t) * (h t - h (t - τ)))) t := by
    have hlin : HasDerivAt (fun s : ℝ => -θ * s) (-θ) t := by
      simpa using (hasDerivAt_id t).const_mul (-θ)
    have he : HasDerivAt (fun s => Real.exp (-θ * s)) (-θ * Real.exp (-θ * t)) t :=
      hlin.exp.congr_deriv (by ring)
    have hGsub : HasDerivAt (fun s : ℝ => G (s - τ)) (h (t - τ)) t := by
      simpa [Function.comp_def] using (hG (t - τ)).comp t ((hasDerivAt_id t).sub_const τ)
    exact (he.mul ((hG t).sub hGsub)).const_mul c
  have hfun_eq : periodicMean θ τ f = fun s => c * (Real.exp (-θ * s) * (G s - G (s - τ))) :=
    funext hq_eq
  rw [hfun_eq]
  refine hd_fun.congr_deriv ?_
  have hftau : f (t - τ) = f t := by
    have := hfp (t - τ)
    simp only [sub_add_cancel] at this
    exact this.symm
  have hhtau : Real.exp (-θ * t) * (h t - h (t - τ)) = (1 - Real.exp (-θ * τ)) * f t := by
    dsimp [h]
    rw [hftau]
    have h1 : Real.exp (-θ * t) * Real.exp (θ * t) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-θ * t) * Real.exp (θ * (t - τ)) = Real.exp (-θ * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-θ * t) * (Real.exp (θ * t) * f t - Real.exp (θ * (t - τ)) * f t)
        = (Real.exp (-θ * t) * Real.exp (θ * t) - Real.exp (-θ * t) * Real.exp (θ * (t - τ))) * f t := by ring
      _ = (1 - Real.exp (-θ * τ)) * f t := by rw [h1, h2]
  have h1a_ne : 1 - Real.exp (-θ * τ) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
  rw [hhtau]
  dsimp [c]
  rw [show θ / (1 - Real.exp (-θ * τ)) *
      (-θ * Real.exp (-θ * t) * (G t - G (t - τ)) + (1 - Real.exp (-θ * τ)) * f t) =
      θ * (f t - θ / (1 - Real.exp (-θ * τ)) * (Real.exp (-θ * t) * (G t - G (t - τ)))) by
    have : θ / (1 - Real.exp (-θ * τ)) * ((1 - Real.exp (-θ * τ)) * f t) = θ * f t := by
      rw [← mul_assoc, div_mul_cancel₀ _ h1a_ne]
    linarith [this]]

end OMA.P_mo_209075_c2

theorem OMA.solution : type_of% @OMA.S_mo_209075_c2.main := by
  intro Ω _ P _ θ σ τ f W X hθ hσ hτ hf hfp hW hX0 hsol
  have hpath : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      X t ω = Real.exp (-θ * t) * X 0 ω
        + (∫ s in (0 : ℝ)..t, θ * Real.exp (-θ * (t - s)) * f s)
        + σ * W t ω
        - θ * σ * (∫ s in (0 : ℝ)..t, Real.exp (-θ * (t - s)) * W s.toNNReal ω) := by
    intro t
    filter_upwards [hW.cont, hsol.continuous_paths, hsol.equation] with ω hWc hXc heq
    exact OMA.P_mo_209075_c2.pathwise_voc hf hWc hXc heq t
  have hX_int : ∀ t : ℝ≥0, Integrable (X t) P := by
    intro t
    have hconv := (OMA.P_mo_209075_c2.brownian_conv_integrable_and_mean_zero hW hθ t).1
    have hrhs : Integrable (fun ω =>
        Real.exp (-θ * t) * X 0 ω
          + (∫ s in (0 : ℝ)..t, θ * Real.exp (-θ * (t - s)) * f s)
          + σ * W t ω
          - θ * σ * (∫ s in (0 : ℝ)..t, Real.exp (-θ * (t - s)) * W s.toNNReal ω)) P :=
      (((hX0.const_mul _).add (integrable_const _)).add ((hW.integrable_eval t).const_mul _)).sub
        (hconv.const_mul _)
    exact hrhs.congr (by filter_upwards [hpath t] with ω hω; exact hω.symm)
  have hEX : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P =
      Real.exp (-θ * t) * (∫ ω, X 0 ω ∂P)
        + ∫ s in (0 : ℝ)..t, θ * Real.exp (-θ * (t - s)) * f s := by
    intro t
    obtain ⟨hconv_int, hconv_zero⟩ :=
      OMA.P_mo_209075_c2.brownian_conv_integrable_and_mean_zero hW hθ t
    rw [integral_congr_ae (hpath t)]
    have h1 := hX0.const_mul (Real.exp (-θ * t))
    have h2 : Integrable (fun _ : Ω =>
        ∫ s in (0 : ℝ)..t, θ * Real.exp (-θ * (t - s)) * f s) P := integrable_const _
    have h3 := (hW.integrable_eval t).const_mul σ
    have h4 := hconv_int.const_mul (θ * σ)
    have h12 : Integrable (fun ω =>
        Real.exp (-θ * t) * X 0 ω
          + ∫ s in (0 : ℝ)..t, θ * Real.exp (-θ * (t - s)) * f s) P := h1.add h2
    have h123 : Integrable (fun ω =>
        (Real.exp (-θ * t) * X 0 ω
          + ∫ s in (0 : ℝ)..t, θ * Real.exp (-θ * (t - s)) * f s)
          + σ * W t ω) P := h12.add h3
    rw [integral_sub h123 h4,
        integral_add h12 h3,
        integral_add h1 h2,
        integral_const_mul, integral_const, integral_const_mul, integral_const_mul,
        hW.integral_eval t, hconv_zero]
    simp
  have hq_per : Function.Periodic (OMA.S_mo_209075_c2.periodicMean θ τ f) τ := by
    intro t
    dsimp [OMA.S_mo_209075_c2.periodicMean]
    congr 1
    apply intervalIntegral.integral_congr
    intro u _
    have : f (t + τ - u) = f (t - u) := by
      have h := hfp (t - u)
      have heq : t + τ - u = t - u + τ := by ring
      rwa [heq]
    dsimp only
    rw [this]
  have htend_diff : Tendsto (fun t : ℝ≥0 =>
      (∫ ω, X t ω ∂P) - OMA.S_mo_209075_c2.periodicMean θ τ f t) atTop (𝓝 0) := by
    have hrew : (fun t : ℝ≥0 =>
        (∫ ω, X t ω ∂P) - OMA.S_mo_209075_c2.periodicMean θ τ f t) =
      fun t : ℝ≥0 => Real.exp (-θ * t) * (∫ ω, X 0 ω ∂P) +
        ((∫ s in (0 : ℝ)..t, θ * Real.exp (-θ * (t - s)) * f s) -
          OMA.S_mo_209075_c2.periodicMean θ τ f t) := by
      ext t; rw [hEX t]; ring
    rw [hrew]
    have h1 : Tendsto (fun t : ℝ≥0 => Real.exp (-θ * t) * (∫ ω, X 0 ω ∂P)) atTop (𝓝 0) := by
      have hbot : Tendsto (fun t : ℝ≥0 => -θ * (t : ℝ)) atTop atBot :=
        (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.mpr hθ)
      simpa using (Real.tendsto_exp_atBot.comp hbot).mul_const (∫ ω, X 0 ω ∂P)
    simpa using h1.add (OMA.P_mo_209075_c2.det_conv_sub_periodicMean_tendsto hθ hτ hf hfp)
  refine ⟨hX_int, hq_per, htend_diff, fun L => ⟨?_, ?_⟩⟩
  · intro hL
    have hq_tend : Tendsto (fun t : ℝ≥0 => OMA.S_mo_209075_c2.periodicMean θ τ f t)
        atTop (𝓝 L) := by
      simpa using hL.sub htend_diff
    have hq_const : ∀ t : ℝ, OMA.S_mo_209075_c2.periodicMean θ τ f t = L := by
      intro t
      let k0 : ℕ := Nat.ceil (max 0 (-t) / τ)
      have hnn : ∀ n : ℕ, 0 ≤ t + ((k0 + n : ℕ) : ℝ) * τ := by
        intro n
        have hk : max 0 (-t) / τ ≤ (k0 : ℝ) := Nat.le_ceil _
        have h1 : max 0 (-t) ≤ (k0 : ℝ) * τ := (div_le_iff₀ hτ).mp hk
        have h2 : -t ≤ (k0 : ℝ) * τ := (le_max_right _ _).trans h1
        have h3 : (0 : ℝ) ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ.le
        push_cast; linarith
      let seq : ℕ → ℝ≥0 := fun n => (t + ((k0 + n : ℕ) : ℝ) * τ).toNNReal
      have hseq_top : Tendsto seq atTop atTop := by
        rw [Filter.tendsto_atTop]
        intro b
        have ht : Tendsto (fun n : ℕ => t + ((k0 + n : ℕ) : ℝ) * τ) atTop atTop := by
          have hn : Tendsto (fun n : ℕ => ((k0 + n : ℕ) : ℝ)) atTop atTop := by
            have hadd : (fun n : ℕ => ((k0 + n : ℕ) : ℝ)) = fun n : ℕ => ((n + k0 : ℕ) : ℝ) := by
              ext n; push_cast; ring
            rw [hadd]
            exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k0)
          exact tendsto_atTop_add_const_left _ t (hn.atTop_mul_const hτ)
        filter_upwards [ht.eventually_ge_atTop (b : ℝ)] with n hn
        exact (Real.le_toNNReal_iff_coe_le (hnn n)).mpr hn
      have h1 : Tendsto (fun n : ℕ => OMA.S_mo_209075_c2.periodicMean θ τ f (seq n)) atTop (𝓝 L) :=
        hq_tend.comp hseq_top
      have h2 : (fun n : ℕ => OMA.S_mo_209075_c2.periodicMean θ τ f (seq n)) =
          fun _ => OMA.S_mo_209075_c2.periodicMean θ τ f t := by
        ext n
        dsimp only [seq]
        rw [Real.coe_toNNReal _ (hnn n)]
        simpa [nsmul_eq_mul] using hq_per.nat_mul (k0 + n) t
      rw [h2] at h1
      exact tendsto_nhds_unique tendsto_const_nhds h1
    intro t
    have hd1 := OMA.P_mo_209075_c2.hasDerivAt_periodicMean hθ hτ hf hfp t
    have hd2 : HasDerivAt (OMA.S_mo_209075_c2.periodicMean θ τ f) 0 t := by
      have : OMA.S_mo_209075_c2.periodicMean θ τ f = fun _ => L := funext hq_const
      rw [this]
      exact hasDerivAt_const t L
    have hzero := hd1.unique hd2
    rw [hq_const t] at hzero
    linarith [(mul_eq_zero.mp hzero).resolve_left hθ.ne']
  · intro hfL
    have hqL : ∀ t : ℝ, OMA.S_mo_209075_c2.periodicMean θ τ f t = L := by
      intro t
      dsimp [OMA.S_mo_209075_c2.periodicMean]
      simp_rw [hfL, intervalIntegral.integral_mul_const]
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) τ,
          HasDerivAt (fun x => -Real.exp (-θ * x) / θ) (Real.exp (-θ * u)) u := by
        intro u _
        have hlin : HasDerivAt (fun x : ℝ => -θ * x) (-θ) u := by
          simpa using (hasDerivAt_id u).const_mul (-θ)
        have h := hlin.exp.neg.div_const θ
        refine h.congr_deriv ?_
        have hθne : θ ≠ 0 := hθ.ne'
        field_simp [hθne]
      have hint : ∫ u in (0 : ℝ)..τ, Real.exp (-θ * u) = (1 - Real.exp (-θ * τ)) / θ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous _).intervalIntegrable 0 τ)]
        simp only [mul_zero, Real.exp_zero]
        ring
      rw [hint]
      have hθne : θ ≠ 0 := hθ.ne'
      have hane : 1 - Real.exp (-θ * τ) ≠ 0 :=
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
      rw [show θ / (1 - Real.exp (-θ * τ)) * (((1 - Real.exp (-θ * τ)) / θ) * L) =
          (θ / θ) * ((1 - Real.exp (-θ * τ)) / (1 - Real.exp (-θ * τ))) * L by ring,
          div_self hθne, div_self hane, one_mul, one_mul]
    have : (fun t : ℝ≥0 => ∫ ω, X t ω ∂P) =
        fun t : ℝ≥0 => ((∫ ω, X t ω ∂P) - OMA.S_mo_209075_c2.periodicMean θ τ f t) + L := by
      ext t; rw [hqL t]; ring
    rw [this]
    simpa using htend_diff.add_const L
