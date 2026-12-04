import OMAStatements.S_mo_241917
import Mathlib

-- Problem: Method of characteristic for a system of first order PDEs (mo-241917)
-- Complete proof of boundary/initial conditions, classical PDE satisfaction on both open
-- characteristic sectors, and uniqueness of classical solutions on each sector.

open OMA.S_mo_241917 MeasureTheory Topology Filter Set

private lemma continuous_param_intervalIntegral {h : ℝ × ℝ → ℝ} (hh : Continuous h) :
    Continuous (fun p : ℝ × ℝ => ∫ σ in (0 : ℝ)..p.1, h (σ, p.2)) := by
  rw [continuous_iff_continuousAt]
  intro ⟨u, v⟩
  have h1 : ContinuousAt (fun p : ℝ × ℝ => ∫ σ in (0 : ℝ)..u, h (σ, p.2)) (u, v) := by
    have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun y σ => h (σ, y)) (by fun_prop) (0 : ℝ) u
    exact (hc.comp continuous_snd).continuousAt
  have h2 : Tendsto (fun p : ℝ × ℝ => ∫ σ in u..p.1, h (σ, p.2)) (𝓝 (u, v)) (𝓝 0) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (u, v) 1).exists_bound_of_continuousOn hh.continuousOn
    have hbound : ∀ᶠ p in 𝓝 (u, v),
        ‖∫ σ in u..p.1, h (σ, p.2)‖ ≤ max C 0 * |p.1 - u| := by
      filter_upwards [Metric.closedBall_mem_nhds (u, v) zero_lt_one] with p hp
      have hp' : max (dist p.1 u) (dist p.2 v) ≤ 1 := by
        simpa [Metric.mem_closedBall, Prod.dist_eq] using hp
      have hp1 : |p.1 - u| ≤ 1 := by
        simpa [Real.dist_eq] using (le_max_left _ _).trans hp'
      have hp2 : |p.2 - v| ≤ 1 := by
        simpa [Real.dist_eq] using (le_max_right _ _).trans hp'
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro σ hσ
      have hσ_mem : (σ, p.2) ∈ Metric.closedBall (u, v) 1 := by
        rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
        refine ⟨?_, by simpa [Real.dist_eq] using hp2⟩
        rw [Real.dist_eq]
        have hσ_icc : σ ∈ uIcc u p.1 := uIoc_subset_uIcc hσ
        rcases le_total u p.1 with hle | hle
        · rw [uIcc_of_le hle] at hσ_icc
          rw [abs_of_nonneg (sub_nonneg.mpr hσ_icc.1)]
          linarith [hσ_icc.2, (abs_le.mp hp1).2]
        · rw [uIcc_of_ge hle] at hσ_icc
          rw [abs_of_nonpos (sub_nonpos.mpr hσ_icc.2)]
          linarith [hσ_icc.1, (abs_le.mp hp1).1]
      exact (hC (σ, p.2) hσ_mem).trans (le_max_left _ _)
    have htend : Tendsto (fun p : ℝ × ℝ => max C 0 * |p.1 - u|) (𝓝 (u, v)) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × ℝ => max C 0 * |p.1 - u|) := by fun_prop
      simpa using (hc.continuousAt (x := (u, v))).tendsto
    exact squeeze_zero_norm' hbound htend
  have heq : (fun p : ℝ × ℝ => ∫ σ in (0 : ℝ)..p.1, h (σ, p.2)) =
      fun p : ℝ × ℝ => (∫ σ in (0 : ℝ)..u, h (σ, p.2)) + ∫ σ in u..p.1, h (σ, p.2) := by
    ext p
    have hint1 : IntervalIntegrable (fun σ => h (σ, p.2)) volume 0 u :=
      (hh.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun σ => h (σ, p.2)) volume u p.1 :=
      (hh.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  rw [heq]
  have hsum : Tendsto (fun p : ℝ × ℝ => (∫ σ in (0 : ℝ)..u, h (σ, p.2)) + ∫ σ in u..p.1, h (σ, p.2))
      (𝓝 (u, v)) (𝓝 ((∫ σ in (0 : ℝ)..u, h (σ, v)) + 0)) := h1.tendsto.add h2
  simpa [ContinuousAt] using hsum

private lemma param_int_hasDerivAt_snd {g g2 : ℝ × ℝ → ℝ}
    (hg : Continuous g) (hg2 : Continuous g2)
    (hd2 : ∀ σ v, HasDerivAt (fun v' => g (σ, v')) (g2 (σ, v)) v) (u v : ℝ) :
    HasDerivAt (fun v' => ∫ σ in (0 : ℝ)..u, g (σ, v'))
      (∫ σ in (0 : ℝ)..u, g2 (σ, v)) v := by
  obtain ⟨C, hC⟩ :=
    (isCompact_uIcc.prod (isCompact_closedBall v 1)).exists_bound_of_continuousOn hg2.continuousOn
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := u) (x₀ := v)
    (s := Metric.closedBall v 1)
    (F := fun v' σ => g (σ, v'))
    (F' := fun v' σ => g2 (σ, v'))
    (bound := fun _ => max C 0)
    (Metric.closedBall_mem_nhds v zero_lt_one)
    (Eventually.of_forall fun v' =>
      (hg.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    ((hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    ((hg2.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun σ hσ x hx =>
      (hC (σ, x) ⟨uIoc_subset_uIcc hσ, hx⟩).trans (le_max_left _ _))
    intervalIntegrable_const
    (Eventually.of_forall fun σ _ x _ => hd2 σ x)
  exact hres.2

private lemma param_int_hasFDerivAt {g g2 : ℝ × ℝ → ℝ}
    (hg : Continuous g) (hg2 : Continuous g2)
    (hd2 : ∀ σ v, HasDerivAt (fun v' => g (σ, v')) (g2 (σ, v)) v) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => ∫ σ in (0 : ℝ)..q.1, g (σ, q.2))
      ((g p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ σ in (0 : ℝ)..p.1, g2 (σ, p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rcases p with ⟨u, v⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set I2 : ℝ := ∫ σ in (0 : ℝ)..u, g2 (σ, v)
  have h1 : (fun q : ℝ × ℝ =>
      (∫ σ in (0 : ℝ)..u, g (σ, v + q.2)) - (∫ σ in (0 : ℝ)..u, g (σ, v)) - q.2 * I2)
      =o[𝓝 (0 : ℝ × ℝ)] id := by
    have hd := (param_int_hasDerivAt_snd hg hg2 hd2 u v).hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hd
    have htsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (continuous_snd.continuousAt (x := (0 : ℝ × ℝ))).tendsto
    have hcomp := hd.comp_tendsto htsnd
    have hle : (fun q : ℝ × ℝ => q.2) =O[𝓝 (0 : ℝ × ℝ)] (id : ℝ × ℝ → ℝ × ℝ) := by
      refine Asymptotics.isBigO_of_le _ (fun q => ?_)
      simpa using norm_snd_le q
    have hres := hcomp.trans_isBigO hle
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hres
  have h2 : (fun q : ℝ × ℝ =>
      (∫ σ in u..(u + q.1), g (σ, v + q.2)) - q.1 * g (u, v))
      =o[𝓝 (0 : ℝ × ℝ)] id := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcont : ContinuousAt g (u, v) := hg.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hδ_ball⟩ := hcont c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with q hq
    have hq_norm : ‖q‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hq
    have hq1 : |q.1| < δ := (by simpa using norm_fst_le q : |q.1| ≤ ‖q‖).trans_lt hq_norm
    have hq2 : |q.2| < δ := (by simpa using norm_snd_le q : |q.2| ≤ ‖q‖).trans_lt hq_norm
    have hsub : (∫ σ in u..(u + q.1), g (σ, v + q.2)) - q.1 * g (u, v) =
        ∫ σ in u..(u + q.1), (g (σ, v + q.2) - g (u, v)) := by
      have hint : IntervalIntegrable (fun σ => g (σ, v + q.2)) volume u (u + q.1) :=
        (hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
        intervalIntegral.integral_const]
      simp [smul_eq_mul]
    rw [hsub]
    have hle_int : ‖∫ σ in u..(u + q.1), (g (σ, v + q.2) - g (u, v))‖ ≤ c * |(u + q.1) - u| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro σ hσ
      have hσ_icc : σ ∈ uIcc u (u + q.1) := uIoc_subset_uIcc hσ
      have hσ_dist : |σ - u| ≤ |q.1| := by
        rcases le_total 0 q.1 with h0 | h0
        · rw [uIcc_of_le (by linarith)] at hσ_icc
          rw [abs_of_nonneg (sub_nonneg.mpr hσ_icc.1), abs_of_nonneg h0]
          linarith [hσ_icc.2]
        · rw [uIcc_of_ge (by linarith)] at hσ_icc
          rw [abs_of_nonpos (sub_nonpos.mpr hσ_icc.2), abs_of_nonpos h0]
          linarith [hσ_icc.1]
      have hdist : dist (σ, v + q.2) (u, v) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · rw [Real.dist_eq]; exact hσ_dist.trans_lt hq1
        · simpa [Real.dist_eq] using hq2
      have := hδ_ball hdist
      simpa [Real.dist_eq] using this.le
    calc ‖∫ σ in u..(u + q.1), (g (σ, v + q.2) - g (u, v))‖
        ≤ c * |(u + q.1) - u| := hle_int
      _ = c * |q.1| := by simp
      _ ≤ c * ‖q‖ := mul_le_mul_of_nonneg_left (by simpa using norm_fst_le q) hc.le
  have hsum := h1.add h2
  refine hsum.congr' (Eventually.of_forall fun q => ?_) (Eventually.of_forall fun _ => rfl)
  have hint1 : IntervalIntegrable (fun σ => g (σ, v + q.2)) volume 0 u :=
    (hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun σ => g (σ, v + q.2)) volume u (u + q.1) :=
    (hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  simp only [Prod.fst_add, Prod.snd_add, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    add_apply, smul_apply, smul_eq_mul, I2]
  linarith [hadj]

private lemma sector1_derivs {Φ : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {F : ℝ → ℝ → ℝ}
    {a t : ℝ} (hlt : a < t) (hΦ : HasFDerivAt Φ L (a, t - a))
    (hF : ∀ a' t', a' ≤ t' → F a' t' = Φ (a', t' - a')) :
    DifferentiableAt ℝ (fun t' => F a t') t ∧
    DifferentiableAt ℝ (fun a' => F a' t) a ∧
    deriv (fun t' => F a t') t + deriv (fun a' => F a' t) a = L (1, 0) := by
  have ht_fderiv : HasDerivAt (fun t' => Φ (a, t' - a)) (L (0, 1)) t := by
    have hinner : HasDerivAt (fun t' : ℝ => (a, t' - a)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t a).prodMk ((hasDerivAt_id t).sub_const a)
    exact hΦ.comp_hasDerivAt t hinner
  have ha_fderiv : HasDerivAt (fun a' => Φ (a', t - a')) (L (1, -1)) a := by
    have hinner : HasDerivAt (fun a' : ℝ => (a', t - a')) ((1 : ℝ), (-1 : ℝ)) a :=
      (hasDerivAt_id a).prodMk ((hasDerivAt_const a t).sub (hasDerivAt_id a) |>.congr_deriv (by ring))
    exact hΦ.comp_hasDerivAt a hinner
  have ht_eq : (fun t' => F a t') =ᶠ[𝓝 t] (fun t' => Φ (a, t' - a)) := by
    filter_upwards [eventually_gt_nhds hlt] with t' ht'
    exact hF a t' ht'.le
  have ha_eq : (fun a' => F a' t) =ᶠ[𝓝 a] (fun a' => Φ (a', t - a')) := by
    filter_upwards [eventually_lt_nhds hlt] with a' ha'
    exact hF a' t ha'.le
  have hdt : HasDerivAt (fun t' => F a t') (L (0, 1)) t := ht_fderiv.congr_of_eventuallyEq ht_eq
  have hda : HasDerivAt (fun a' => F a' t) (L (1, -1)) a := ha_fderiv.congr_of_eventuallyEq ha_eq
  refine ⟨hdt.differentiableAt, hda.differentiableAt, ?_⟩
  rw [hdt.deriv, hda.deriv, ← map_add]
  have hp : ((0 : ℝ), (1 : ℝ)) + ((1 : ℝ), (-1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) := by
    ext <;> norm_num
  rw [hp]

private lemma sector2_derivs {Φ : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {F : ℝ → ℝ → ℝ}
    {a t : ℝ} (hlt : t < a) (hΦ : HasFDerivAt Φ L (t, a - t))
    (hF : ∀ a' t', t' < a' → F a' t' = Φ (t', a' - t')) :
    DifferentiableAt ℝ (fun t' => F a t') t ∧
    DifferentiableAt ℝ (fun a' => F a' t) a ∧
    deriv (fun t' => F a t') t + deriv (fun a' => F a' t) a = L (1, 0) := by
  have ht_fderiv : HasDerivAt (fun t' => Φ (t', a - t')) (L (1, -1)) t := by
    have hinner : HasDerivAt (fun t' : ℝ => (t', a - t')) ((1 : ℝ), (-1 : ℝ)) t :=
      (hasDerivAt_id t).prodMk ((hasDerivAt_const t a).sub (hasDerivAt_id t) |>.congr_deriv (by ring))
    exact hΦ.comp_hasDerivAt t hinner
  have ha_fderiv : HasDerivAt (fun a' => Φ (t, a' - t)) (L (0, 1)) a := by
    have hinner : HasDerivAt (fun a' : ℝ => (t, a' - t)) ((0 : ℝ), (1 : ℝ)) a :=
      (hasDerivAt_const a t).prodMk ((hasDerivAt_id a).sub_const t)
    exact hΦ.comp_hasDerivAt a hinner
  have ht_eq : (fun t' => F a t') =ᶠ[𝓝 t] (fun t' => Φ (t', a - t')) := by
    filter_upwards [eventually_lt_nhds hlt] with t' ht'
    exact hF a t' ht'
  have ha_eq : (fun a' => F a' t) =ᶠ[𝓝 a] (fun a' => Φ (t, a' - t)) := by
    filter_upwards [eventually_gt_nhds hlt] with a' ha'
    exact hF a' t ha'
  have hdt : HasDerivAt (fun t' => F a t') (L (1, -1)) t := ht_fderiv.congr_of_eventuallyEq ht_eq
  have hda : HasDerivAt (fun a' => F a' t) (L (0, 1)) a := ha_fderiv.congr_of_eventuallyEq ha_eq
  refine ⟨hdt.differentiableAt, hda.differentiableAt, ?_⟩
  rw [hdt.deriv, hda.deriv, ← map_add]
  have hp : ((1 : ℝ), (-1 : ℝ)) + ((0 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) := by
    ext <;> norm_num
  rw [hp]

private lemma const_of_hasDerivAt_zero {f : ℝ → ℝ} {T : ℝ}
    (hcont : ContinuousOn f (Icc 0 T))
    (hderiv : ∀ x ∈ Ioo 0 T, HasDerivAt f 0 x) :
    ∀ x ∈ Icc 0 T, f x = f 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · rfl
  · have hsub_icc : Icc 0 x ⊆ Icc 0 T := fun y hy => ⟨hy.1, hy.2.trans hx.2⟩
    have hsub_ioo : Ioo 0 x ⊆ Ioo 0 T := fun y hy => ⟨hy.1, hy.2.trans_le hx.2⟩
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope f (fun _ => 0) hpos (hcont.mono hsub_icc)
        (fun y hy => hderiv y (hsub_ioo hy))
    have hne : x - 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpos)
    have hnum : f x - f 0 = 0 := by
      have := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
      exact this
    linarith

private lemma char_ode_uniqueness {η r T : ℝ} {s i l φ : ℝ → ℝ}
    (hT : 0 ≤ T) (hφ : Continuous φ)
    (hs_cont : ContinuousOn s (Icc 0 T))
    (hi_cont : ContinuousOn i (Icc 0 T))
    (hl_cont : ContinuousOn l (Icc 0 T))
    (hs_deriv : ∀ x ∈ Ioo 0 T, HasDerivAt s (-φ x * s x) x)
    (hi_deriv : ∀ x ∈ Ioo 0 T, HasDerivAt i (φ x * s x - η * i x + r * l x) x)
    (hl_deriv : ∀ x ∈ Ioo 0 T, HasDerivAt l (η * i x - r * l x) x) :
    s T = s 0 * Real.exp (- ∫ σ in (0 : ℝ)..T, φ σ) ∧
    i T = (s 0 + i 0 + l 0) - s T - l T ∧
    l T = Real.exp (-(η + r) * T) *
      (l 0 + η * ∫ σ in (0 : ℝ)..T,
        Real.exp ((η + r) * σ) *
          ((s 0 + i 0 + l 0) - s 0 * Real.exp (- ∫ τ in (0 : ℝ)..σ, φ τ))) := by
  let E : ℝ → ℝ := fun x => ∫ σ in (0 : ℝ)..x, φ σ
  have hE_deriv : ∀ x, HasDerivAt E (φ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _)
      (hφ.stronglyMeasurableAtFilter volume (𝓝 x)) hφ.continuousAt
  have hE_cont : Continuous E := Differentiable.continuous (fun x => (hE_deriv x).differentiableAt)
  have hs_all : ∀ x ∈ Icc 0 T, s x = s 0 * Real.exp (- E x) := by
    have hconst := const_of_hasDerivAt_zero
      (f := fun x => s x * Real.exp (E x))
      (hs_cont.mul (Real.continuous_exp.comp hE_cont).continuousOn)
      (fun x hx => ((hs_deriv x hx).mul ((hE_deriv x).exp)).congr_deriv (by ring))
    intro x hx
    have heq := hconst x hx
    simp only [E, intervalIntegral.integral_same, Real.exp_zero, mul_one] at heq
    calc s x = s x * Real.exp (E x) * Real.exp (- E x) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = s 0 * Real.exp (- E x) := by rw [heq]
  have hsum_all : ∀ x ∈ Icc 0 T, s x + i x + l x = s 0 + i 0 + l 0 := by
    have hconst := const_of_hasDerivAt_zero
      (f := fun x => s x + i x + l x)
      ((hs_cont.add hi_cont).add hl_cont)
      (fun x hx => (((hs_deriv x hx).add (hi_deriv x hx)).add (hl_deriv x hx)).congr_deriv (by ring))
    exact hconst
  let G : ℝ → ℝ := fun σ => Real.exp ((η + r) * σ) * ((s 0 + i 0 + l 0) - s 0 * Real.exp (- E σ))
  have hG_cont : Continuous G := by
    have h1 : Continuous (fun σ => Real.exp ((η + r) * σ)) := by fun_prop
    have h2 : Continuous (fun σ => (s 0 + i 0 + l 0) - s 0 * Real.exp (- E σ)) :=
      continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp hE_cont.neg))
    exact h1.mul h2
  let J : ℝ → ℝ := fun x => ∫ σ in (0 : ℝ)..x, G σ
  have hJ_deriv : ∀ x, HasDerivAt J (G x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable _ _)
      (hG_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hG_cont.continuousAt
  have hJ_cont : Continuous J := Differentiable.continuous (fun x => (hJ_deriv x).differentiableAt)
  have hl_const := const_of_hasDerivAt_zero
    (f := fun x => Real.exp ((η + r) * x) * l x - η * J x)
    (((by fun_prop : Continuous (fun x => Real.exp ((η + r) * x))).continuousOn.mul hl_cont).sub
      (continuous_const.mul hJ_cont).continuousOn)
    (fun x hx => by
      have hexp : HasDerivAt (fun y => Real.exp ((η + r) * y)) ((η + r) * Real.exp ((η + r) * x)) x :=
        (((hasDerivAt_id x).const_mul (η + r)).exp).congr_deriv (by simp; ring)
      have hd1 := hexp.mul (hl_deriv x hx)
      have hd2 := (hJ_deriv x).const_mul η
      have hd := hd1.sub hd2
      have hx_icc : x ∈ Icc 0 T := Ioo_subset_Icc_self hx
      have hsi : (s 0 + i 0 + l 0) - s 0 * Real.exp (- E x) = i x + l x := by
        linarith [hs_all x hx_icc, hsum_all x hx_icc]
      exact hd.congr_deriv (by dsimp only [G]; rw [hsi]; ring))
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hl_eq := hl_const T hT_mem
  simp only [J, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, sub_zero] at hl_eq
  have hl_T : l T = Real.exp (-(η + r) * T) * (l 0 + η * ∫ σ in (0 : ℝ)..T, G σ) := by
    have hmul : Real.exp ((η + r) * T) * l T = l 0 + η * ∫ σ in (0 : ℝ)..T, G σ := by linarith
    calc l T = Real.exp (-(η + r) * T) * (Real.exp ((η + r) * T) * l T) := by
          rw [← mul_assoc, ← Real.exp_add]
          have : -(η + r) * T + (η + r) * T = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
      _ = Real.exp (-(η + r) * T) * (l 0 + η * ∫ σ in (0 : ℝ)..T, G σ) := by rw [hmul]
  refine ⟨hs_all T hT_mem, ?_, hl_T⟩
  linarith [hsum_all T hT_mem]

private lemma diag_hasDerivAt {F : ℝ → ℝ → ℝ} {a0 t0 x : ℝ}
    (hdiff : DifferentiableAt ℝ (Function.uncurry F) (a0 + x, t0 + x)) :
    HasDerivAt (fun s => F (a0 + s) (t0 + s))
      (deriv (fun t' => F (a0 + x) t') (t0 + x) + deriv (fun a' => F a' (t0 + x)) (a0 + x)) x := by
  set L := fderiv ℝ (Function.uncurry F) (a0 + x, t0 + x)
  have hF : HasFDerivAt (Function.uncurry F) L (a0 + x, t0 + x) := hdiff.hasFDerivAt
  have hdt : HasDerivAt (fun t' => F (a0 + x) t') (L (0, 1)) (t0 + x) := by
    have hinner : HasDerivAt (fun t' : ℝ => (a0 + x, t')) ((0 : ℝ), (1 : ℝ)) (t0 + x) :=
      (hasDerivAt_const (t0 + x) (a0 + x)).prodMk (hasDerivAt_id (t0 + x))
    exact hF.comp_hasDerivAt (t0 + x) hinner
  have hda : HasDerivAt (fun a' => F a' (t0 + x)) (L (1, 0)) (a0 + x) := by
    have hinner : HasDerivAt (fun a' : ℝ => (a', t0 + x)) ((1 : ℝ), (0 : ℝ)) (a0 + x) :=
      (hasDerivAt_id (a0 + x)).prodMk (hasDerivAt_const (a0 + x) (t0 + x))
    exact hF.comp_hasDerivAt (a0 + x) hinner
  have hdiag : HasDerivAt (fun s => F (a0 + s) (t0 + s)) (L (1, 1)) x := by
    have hinner : HasDerivAt (fun s : ℝ => (a0 + s, t0 + s)) ((1 : ℝ), (1 : ℝ)) x :=
      ((hasDerivAt_id x).const_add a0).prodMk ((hasDerivAt_id x).const_add t0)
    exact hF.comp_hasDerivAt x hinner
  rw [hdt.deriv, hda.deriv, ← map_add]
  have hp : ((0 : ℝ), (1 : ℝ)) + ((1 : ℝ), (0 : ℝ)) = ((1 : ℝ), (1 : ℝ)) := by
    ext <;> norm_num
  rw [hp]
  exact hdiag

theorem OMA.solution : type_of% @OMA.S_mo_241917.main := by
  intro lam η r S0 I0 L0 hlam hS0 hI0 hL0
  have hlam_cont : Continuous (Function.uncurry lam) := hlam.continuous
  have hlam_fd_cont : Continuous (fun p => fderiv ℝ (Function.uncurry lam) p) :=
    hlam.continuous_fderiv one_ne_zero
  -- Part 1: boundary conditions at a = 0, t >= 0
  have hpart1 : ∀ t : ℝ, 0 ≤ t →
      solS lam S0 0 t = 1 ∧
      solI lam η r S0 I0 L0 0 t = 0 ∧
      solL lam η r S0 I0 L0 0 t = 0 := by
    intro t ht
    simp [solS, solI, solL, ht]
  -- Part 2: initial conditions at t = 0, a > 0
  have hpart2 : ∀ a : ℝ, 0 < a →
      solS lam S0 a 0 = S0 a ∧
      solI lam η r S0 I0 L0 a 0 = I0 a ∧
      solL lam η r S0 I0 L0 a 0 = L0 a := by
    intro a ha
    have hna : ¬ (a ≤ (0 : ℝ)) := not_le.mpr ha
    refine ⟨by simp [solS, hna], by simp [solI, solS, solL, hna]; ring, by simp [solL, hna]⟩
  -- Part 3: classical PDE on both open sectors
  have hpart3 : ∀ a t : ℝ, 0 < a → 0 < t → a ≠ t →
      SatisfiesPDE lam η r (solS lam S0) (solI lam η r S0 I0 L0) (solL lam η r S0 I0 L0) a t := by
    intro a t ha ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- Sector 1: 0 < a < t, characteristic coordinates (u, v) = (a, t - a)
      let g1 : ℝ × ℝ → ℝ := fun p => lam p.1 (p.2 + p.1)
      let g1_2 : ℝ × ℝ → ℝ := fun p => fderiv ℝ (Function.uncurry lam) (p.1, p.2 + p.1) (0, 1)
      have hg1_cont : Continuous g1 :=
        hlam_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_fst))
      have hg1_2_cont : Continuous g1_2 := by
        have hc : Continuous (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry lam) (p.1, p.2 + p.1)) :=
          hlam_fd_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_fst))
        exact hc.clm_apply continuous_const
      have hg1_d2 : ∀ σ v, HasDerivAt (fun v' => g1 (σ, v')) (g1_2 (σ, v)) v := by
        intro σ v
        have hfd := (hlam.differentiable one_ne_zero (σ, v + σ)).hasFDerivAt
        have hinner : HasDerivAt (fun v' : ℝ => (σ, v' + σ)) ((0 : ℝ), (1 : ℝ)) v :=
          (hasDerivAt_const v σ).prodMk ((hasDerivAt_id v).add_const σ)
        exact hfd.comp_hasDerivAt v hinner
      let U1 : ℝ × ℝ → ℝ := fun p => ∫ σ in (0 : ℝ)..p.1, g1 (σ, p.2)
      let U1_2 : ℝ × ℝ → ℝ := fun p => ∫ σ in (0 : ℝ)..p.1, g1_2 (σ, p.2)
      have hU1_fderiv : ∀ p, HasFDerivAt U1
          ((g1 p) • ContinuousLinearMap.fst ℝ ℝ ℝ + (U1_2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        param_int_hasFDerivAt hg1_cont hg1_2_cont hg1_d2
      have hU1_cont : Continuous U1 := continuous_param_intervalIntegral hg1_cont
      have hU1_2_cont : Continuous U1_2 := continuous_param_intervalIntegral hg1_2_cont
      let S1 : ℝ × ℝ → ℝ := fun p => Real.exp (- U1 p)
      have hS1_fderiv : ∀ p, HasFDerivAt S1
          ((-S1 p) • ((g1 p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (U1_2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
        intro p
        have hneg : HasFDerivAt (fun x => -U1 x)
            (-(g1 p • ContinuousLinearMap.fst ℝ ℝ ℝ + U1_2 p • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
          (hU1_fderiv p).neg
        have hexp : HasFDerivAt S1
            (Real.exp (-U1 p) •
              -(g1 p • ContinuousLinearMap.fst ℝ ℝ ℝ + U1_2 p • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
          hneg.exp
        exact hexp.congr_fderiv (ContinuousLinearMap.ext fun q => by simp [S1]; ring)
      have hS1_cont : Continuous S1 := Real.continuous_exp.comp hU1_cont.neg
      let g2 : ℝ × ℝ → ℝ := fun p => Real.exp ((η + r) * p.1) * (1 - S1 p)
      let g2_2 : ℝ × ℝ → ℝ := fun p => Real.exp ((η + r) * p.1) * (S1 p * U1_2 p)
      have hg2_cont : Continuous g2 :=
        (by fun_prop : Continuous (fun p : ℝ × ℝ => Real.exp ((η + r) * p.1))).mul
          (continuous_const.sub hS1_cont)
      have hg2_2_cont : Continuous g2_2 :=
        (by fun_prop : Continuous (fun p : ℝ × ℝ => Real.exp ((η + r) * p.1))).mul
          (hS1_cont.mul hU1_2_cont)
      have hg2_d2 : ∀ σ v, HasDerivAt (fun v' => g2 (σ, v')) (g2_2 (σ, v)) v := by
        intro σ v
        have hinner : HasDerivAt (fun v' : ℝ => (σ, v')) ((0 : ℝ), (1 : ℝ)) v :=
          (hasDerivAt_const v σ).prodMk (hasDerivAt_id v)
        have hS1_d : HasDerivAt (fun v' => S1 (σ, v')) (-S1 (σ, v) * U1_2 (σ, v)) v :=
          ((hS1_fderiv (σ, v)).comp_hasDerivAt v hinner).congr_deriv (by simp)
        have h1m := (hasDerivAt_const v (1 : ℝ)).sub hS1_d
        have hmul := h1m.const_mul (Real.exp ((η + r) * σ))
        exact hmul.congr_deriv (by dsimp only [g2_2]; ring)
      let W1 : ℝ × ℝ → ℝ := fun p => ∫ σ in (0 : ℝ)..p.1, g2 (σ, p.2)
      let W1_2 : ℝ × ℝ → ℝ := fun p => ∫ σ in (0 : ℝ)..p.1, g2_2 (σ, p.2)
      have hW1_fderiv : ∀ p, HasFDerivAt W1
          ((g2 p) • ContinuousLinearMap.fst ℝ ℝ ℝ + (W1_2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        param_int_hasFDerivAt hg2_cont hg2_2_cont hg2_d2
      let L1 : ℝ × ℝ → ℝ := fun p => η * Real.exp (-(η + r) * p.1) * W1 p
      let p0 : ℝ × ℝ := (a, t - a)
      have hL1_fderiv : HasFDerivAt L1
          ((-(η + r) * (η * Real.exp (-(η + r) * p0.1) * W1 p0) +
              η * Real.exp (-(η + r) * p0.1) * g2 p0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (η * Real.exp (-(η + r) * p0.1) * W1_2 p0) • ContinuousLinearMap.snd ℝ ℝ ℝ) p0 := by
        have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p0 :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
        have hlin : HasFDerivAt (fun p : ℝ × ℝ => -(η + r) * p.1)
            ((-(η + r)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p0 := hfst.const_mul (-(η + r))
        have hexp : HasFDerivAt (fun p : ℝ × ℝ => η * Real.exp (-(η + r) * p.1))
            ((η * Real.exp (-(η + r) * p0.1) * -(η + r)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p0 :=
          ((hlin.exp).const_mul η).congr_fderiv (ContinuousLinearMap.ext fun q => by simp; ring)
        have hmul : HasFDerivAt L1 _ p0 := hexp.mul (hW1_fderiv p0)
        exact hmul.congr_fderiv (ContinuousLinearMap.ext fun q => by simp; ring)
      let I1 : ℝ × ℝ → ℝ := fun p => 1 - S1 p - L1 p
      have hI1_fderiv : HasFDerivAt I1 _ p0 :=
        ((hasFDerivAt_const (1 : ℝ) p0).sub (hS1_fderiv p0)).sub hL1_fderiv
      have hS_sec := sector1_derivs (F := solS lam S0) hlt (hS1_fderiv p0) (fun a' t' hle => by
        simp [solS, hle, S1, U1, g1])
      have hL_sec := sector1_derivs (F := solL lam η r S0 I0 L0) hlt hL1_fderiv (fun a' t' hle => by
        simp [solL, hle, L1, W1, g2, S1, U1, g1])
      have hI_sec := sector1_derivs (F := solI lam η r S0 I0 L0) hlt hI1_fderiv (fun a' t' hle => by
        simp [solI, solS, solL, hle, I1, L1, W1, g2, S1, U1, g1])
      have hS_val : solS lam S0 a t = S1 p0 := by simp [solS, hlt.le, S1, U1, g1, p0]
      have hL_val : solL lam η r S0 I0 L0 a t = L1 p0 := by
        simp [solL, hlt.le, L1, W1, g2, S1, U1, g1, p0]
      have hI_val : solI lam η r S0 I0 L0 a t = I1 p0 := by
        simp [solI, solS, solL, hlt.le, I1, L1, W1, g2, S1, U1, g1, p0]
      have hlam_val : g1 p0 = lam a t := by simp [g1, p0]
      have hexp_cancel : Real.exp (-(η + r) * a) * Real.exp ((η + r) * a) = 1 := by
        rw [← Real.exp_add]; have : -(η + r) * a + (η + r) * a = 0 := by ring
        rw [this, Real.exp_zero]
      refine ⟨hS_sec.1, hS_sec.2.1, hI_sec.1, hI_sec.2.1, hL_sec.1, hL_sec.2.1, ?_, ?_, ?_⟩
      · rw [hS_sec.2.2, hS_val]
        simp [hlam_val]
        ring
      · rw [hI_sec.2.2, hS_val, hI_val, hL_val]
        simp only [sub_apply, neg_apply, add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
          mul_one, mul_zero, add_zero, zero_sub, g2, I1, L1, p0, hlam_val]
        calc -(-S1 (a, t - a) * lam a t) -
            (-(η + r) * (η * Real.exp (-(η + r) * a) * W1 (a, t - a)) +
              η * Real.exp (-(η + r) * a) * (Real.exp ((η + r) * a) * (1 - S1 (a, t - a))))
            = -(-S1 (a, t - a) * lam a t) -
              (-(η + r) * (η * Real.exp (-(η + r) * a) * W1 (a, t - a)) +
                η * (Real.exp (-(η + r) * a) * Real.exp ((η + r) * a)) * (1 - S1 (a, t - a))) := by ring
          _ = lam a t * S1 (a, t - a) -
              η * (1 - S1 (a, t - a) - η * Real.exp (-(η + r) * a) * W1 (a, t - a)) +
              r * (η * Real.exp (-(η + r) * a) * W1 (a, t - a)) := by rw [hexp_cancel]; ring
      · rw [hL_sec.2.2, hI_val, hL_val]
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
          mul_one, mul_zero, add_zero, g2, I1, L1, p0]
        calc -(η + r) * (η * Real.exp (-(η + r) * a) * W1 (a, t - a)) +
            η * Real.exp (-(η + r) * a) * (Real.exp ((η + r) * a) * (1 - S1 (a, t - a)))
            = -(η + r) * (η * Real.exp (-(η + r) * a) * W1 (a, t - a)) +
              η * (Real.exp (-(η + r) * a) * Real.exp ((η + r) * a)) * (1 - S1 (a, t - a)) := by ring
          _ = η * (1 - S1 (a, t - a) - η * Real.exp (-(η + r) * a) * W1 (a, t - a)) -
              r * (η * Real.exp (-(η + r) * a) * W1 (a, t - a)) := by rw [hexp_cancel]; ring
    · -- Sector 2: 0 < t < a, characteristic coordinates (u, v) = (t, a - t)
      let g1 : ℝ × ℝ → ℝ := fun p => lam (p.2 + p.1) p.1
      let g1_2 : ℝ × ℝ → ℝ := fun p => fderiv ℝ (Function.uncurry lam) (p.2 + p.1, p.1) (1, 0)
      have hg1_cont : Continuous g1 :=
        hlam_cont.comp ((continuous_snd.add continuous_fst).prodMk continuous_fst)
      have hg1_2_cont : Continuous g1_2 := by
        have hc : Continuous (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry lam) (p.2 + p.1, p.1)) :=
          hlam_fd_cont.comp ((continuous_snd.add continuous_fst).prodMk continuous_fst)
        exact hc.clm_apply continuous_const
      have hg1_d2 : ∀ σ v, HasDerivAt (fun v' => g1 (σ, v')) (g1_2 (σ, v)) v := by
        intro σ v
        have hfd := (hlam.differentiable one_ne_zero (v + σ, σ)).hasFDerivAt
        have hinner : HasDerivAt (fun v' : ℝ => (v' + σ, σ)) ((1 : ℝ), (0 : ℝ)) v :=
          ((hasDerivAt_id v).add_const σ).prodMk (hasDerivAt_const v σ)
        exact hfd.comp_hasDerivAt v hinner
      let U2 : ℝ × ℝ → ℝ := fun p => ∫ σ in (0 : ℝ)..p.1, g1 (σ, p.2)
      let U2_2 : ℝ × ℝ → ℝ := fun p => ∫ σ in (0 : ℝ)..p.1, g1_2 (σ, p.2)
      have hU2_fderiv : ∀ p, HasFDerivAt U2
          ((g1 p) • ContinuousLinearMap.fst ℝ ℝ ℝ + (U2_2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        param_int_hasFDerivAt hg1_cont hg1_2_cont hg1_d2
      have hU2_cont : Continuous U2 := continuous_param_intervalIntegral hg1_cont
      have hU2_2_cont : Continuous U2_2 := continuous_param_intervalIntegral hg1_2_cont
      have hS0_cont : Continuous S0 := hS0.continuous
      have hI0_cont : Continuous I0 := hI0.continuous
      have hL0_cont : Continuous L0 := hL0.continuous
      have hS0_d : ∀ v, HasDerivAt S0 (deriv S0 v) v := fun v => (hS0.differentiable one_ne_zero v).hasDerivAt
      have hI0_d : ∀ v, HasDerivAt I0 (deriv I0 v) v := fun v => (hI0.differentiable one_ne_zero v).hasDerivAt
      have hL0_d : ∀ v, HasDerivAt L0 (deriv L0 v) v := fun v => (hL0.differentiable one_ne_zero v).hasDerivAt
      have hS0_dc : Continuous (deriv S0) := hS0.continuous_deriv le_rfl
      have hI0_dc : Continuous (deriv I0) := hI0.continuous_deriv le_rfl
      have hL0_dc : Continuous (deriv L0) := hL0.continuous_deriv le_rfl
      let C0 : ℝ → ℝ := fun v => S0 v + I0 v + L0 v
      let C0' : ℝ → ℝ := fun v => deriv S0 v + deriv I0 v + deriv L0 v
      have hC0_d : ∀ v, HasDerivAt C0 (C0' v) v := fun v => ((hS0_d v).add (hI0_d v)).add (hL0_d v)
      have hC0_cont : Continuous C0 := (hS0_cont.add hI0_cont).add hL0_cont
      have hC0'_cont : Continuous C0' := (hS0_dc.add hI0_dc).add hL0_dc
      let E2 : ℝ × ℝ → ℝ := fun p => Real.exp (- U2 p)
      let S2 : ℝ × ℝ → ℝ := fun p => S0 p.2 * E2 p
      have hE2_fderiv : ∀ p, HasFDerivAt E2
          ((-E2 p) • ((g1 p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (U2_2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
        intro p
        have hexp : HasFDerivAt E2 _ p := (hU2_fderiv p).neg.exp
        exact hexp.congr_fderiv (ContinuousLinearMap.ext fun q => by simp [E2]; ring)
      have hS2_fderiv : ∀ p, HasFDerivAt S2
          ((-g1 p * S2 p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (deriv S0 p.2 * E2 p - S2 p * U2_2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        intro p
        have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        have hS0p : HasFDerivAt (fun q : ℝ × ℝ => S0 q.2)
            ((deriv S0 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
          ((hS0_d p.2).comp_hasFDerivAt p hsnd).congr_fderiv (ContinuousLinearMap.ext fun q => by simp)
        have hmul : HasFDerivAt S2 _ p := hS0p.mul (hE2_fderiv p)
        exact hmul.congr_fderiv (ContinuousLinearMap.ext fun q => by simp [S2]; ring)
      have hE2_cont : Continuous E2 := Real.continuous_exp.comp hU2_cont.neg
      have hS2_cont : Continuous S2 := (hS0_cont.comp continuous_snd).mul hE2_cont
      let g2 : ℝ × ℝ → ℝ := fun p => Real.exp ((η + r) * p.1) * (C0 p.2 - S2 p)
      let g2_2 : ℝ × ℝ → ℝ := fun p =>
        Real.exp ((η + r) * p.1) * (C0' p.2 - (deriv S0 p.2 * E2 p - S2 p * U2_2 p))
      have hg2_cont : Continuous g2 :=
        (by fun_prop : Continuous (fun p : ℝ × ℝ => Real.exp ((η + r) * p.1))).mul
          ((hC0_cont.comp continuous_snd).sub hS2_cont)
      have hg2_2_cont : Continuous g2_2 :=
        (by fun_prop : Continuous (fun p : ℝ × ℝ => Real.exp ((η + r) * p.1))).mul
          ((hC0'_cont.comp continuous_snd).sub
            (((hS0_dc.comp continuous_snd).mul hE2_cont).sub (hS2_cont.mul hU2_2_cont)))
      have hg2_d2 : ∀ σ v, HasDerivAt (fun v' => g2 (σ, v')) (g2_2 (σ, v)) v := by
        intro σ v
        have hinner : HasDerivAt (fun v' : ℝ => (σ, v')) ((0 : ℝ), (1 : ℝ)) v :=
          (hasDerivAt_const v σ).prodMk (hasDerivAt_id v)
        have hS2_d : HasDerivAt (fun v' => S2 (σ, v'))
            (deriv S0 v * E2 (σ, v) - S2 (σ, v) * U2_2 (σ, v)) v :=
          ((hS2_fderiv (σ, v)).comp_hasDerivAt v hinner).congr_deriv (by simp)
        have hsub := (hC0_d v).sub hS2_d
        exact hsub.const_mul (Real.exp ((η + r) * σ))
      let W2 : ℝ × ℝ → ℝ := fun p => ∫ σ in (0 : ℝ)..p.1, g2 (σ, p.2)
      let W2_2 : ℝ × ℝ → ℝ := fun p => ∫ σ in (0 : ℝ)..p.1, g2_2 (σ, p.2)
      have hW2_fderiv : ∀ p, HasFDerivAt W2
          ((g2 p) • ContinuousLinearMap.fst ℝ ℝ ℝ + (W2_2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        param_int_hasFDerivAt hg2_cont hg2_2_cont hg2_d2
      let L2 : ℝ × ℝ → ℝ := fun p => Real.exp (-(η + r) * p.1) * (L0 p.2 + η * W2 p)
      let p0 : ℝ × ℝ := (t, a - t)
      have hL2_fderiv : HasFDerivAt L2
          ((-(η + r) * L2 p0 + η * Real.exp (-(η + r) * p0.1) * g2 p0) •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
            (Real.exp (-(η + r) * p0.1) * (deriv L0 p0.2 + η * W2_2 p0)) •
              ContinuousLinearMap.snd ℝ ℝ ℝ) p0 := by
        have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p0 :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
        have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p0 :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        have hexp : HasFDerivAt (fun p : ℝ × ℝ => Real.exp (-(η + r) * p.1))
            ((-(η + r) * Real.exp (-(η + r) * p0.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p0 :=
          ((hfst.const_mul (-(η + r))).exp).congr_fderiv (ContinuousLinearMap.ext fun q => by simp; ring)
        have hL0p : HasFDerivAt (fun p : ℝ × ℝ => L0 p.2)
            ((deriv L0 p0.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p0 :=
          ((hL0_d p0.2).comp_hasFDerivAt p0 hsnd).congr_fderiv (ContinuousLinearMap.ext fun q => by simp)
        have hbr := hL0p.add ((hW2_fderiv p0).const_mul η)
        have hmul : HasFDerivAt L2 _ p0 := hexp.mul hbr
        exact hmul.congr_fderiv (ContinuousLinearMap.ext fun q => by simp [L2]; ring)
      let I2 : ℝ × ℝ → ℝ := fun p => C0 p.2 - S2 p - L2 p
      have hC0p : HasFDerivAt (fun p : ℝ × ℝ => C0 p.2)
          ((C0' p0.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p0 := by
        have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p0 :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        exact ((hC0_d p0.2).comp_hasFDerivAt p0 hsnd).congr_fderiv (ContinuousLinearMap.ext fun q => by simp)
      have hI2_fderiv : HasFDerivAt I2 _ p0 := (hC0p.sub (hS2_fderiv p0)).sub hL2_fderiv
      have hS_sec := sector2_derivs (F := solS lam S0) hgt (hS2_fderiv p0) (fun a' t' hlt' => by
        have hna : ¬ (a' ≤ t') := not_le.mpr hlt'
        simp [solS, hna, S2, E2, U2, g1])
      have hL_sec := sector2_derivs (F := solL lam η r S0 I0 L0) hgt hL2_fderiv (fun a' t' hlt' => by
        have hna : ¬ (a' ≤ t') := not_le.mpr hlt'
        simp [solL, hna, L2, W2, g2, C0, S2, E2, U2, g1])
      have hI_sec := sector2_derivs (F := solI lam η r S0 I0 L0) hgt hI2_fderiv (fun a' t' hlt' => by
        have hna : ¬ (a' ≤ t') := not_le.mpr hlt'
        simp [solI, solS, solL, hna, I2, L2, W2, g2, C0, S2, E2, U2, g1])
      have hna : ¬ (a ≤ t) := not_le.mpr hgt
      have hS_val : solS lam S0 a t = S2 p0 := by simp [solS, hna, S2, E2, U2, g1, p0]
      have hL_val : solL lam η r S0 I0 L0 a t = L2 p0 := by
        simp [solL, hna, L2, W2, g2, C0, S2, E2, U2, g1, p0]
      have hI_val : solI lam η r S0 I0 L0 a t = I2 p0 := by
        simp [solI, solS, solL, hna, I2, L2, W2, g2, C0, S2, E2, U2, g1, p0]
      have hlam_val : g1 p0 = lam a t := by simp [g1, p0]
      have hexp_cancel : Real.exp (-(η + r) * t) * Real.exp ((η + r) * t) = 1 := by
        rw [← Real.exp_add]; have : -(η + r) * t + (η + r) * t = 0 := by ring
        rw [this, Real.exp_zero]
      refine ⟨hS_sec.1, hS_sec.2.1, hI_sec.1, hI_sec.2.1, hL_sec.1, hL_sec.2.1, ?_, ?_, ?_⟩
      · rw [hS_sec.2.2, hS_val]
        simp [hlam_val]
      · rw [hI_sec.2.2, hS_val, hI_val, hL_val]
        simp only [sub_apply, add_apply,
          smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero, zero_sub,
          g2, I2, p0, hlam_val]
        calc -(-lam a t * S2 (t, a - t)) -
            (-(η + r) * L2 (t, a - t) +
              η * Real.exp (-(η + r) * t) * (Real.exp ((η + r) * t) * (C0 (a - t) - S2 (t, a - t))))
            = -(-lam a t * S2 (t, a - t)) -
              (-(η + r) * L2 (t, a - t) +
                η * (Real.exp (-(η + r) * t) * Real.exp ((η + r) * t)) *
                  (C0 (a - t) - S2 (t, a - t))) := by ring
          _ = lam a t * S2 (t, a - t) - η * (C0 (a - t) - S2 (t, a - t) - L2 (t, a - t)) +
              r * L2 (t, a - t) := by rw [hexp_cancel]; ring
      · rw [hL_sec.2.2, hI_val, hL_val]
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
          mul_one, mul_zero, add_zero, g2, I2, p0]
        calc -(η + r) * L2 (t, a - t) +
            η * Real.exp (-(η + r) * t) * (Real.exp ((η + r) * t) * (C0 (a - t) - S2 (t, a - t)))
            = -(η + r) * L2 (t, a - t) +
              η * (Real.exp (-(η + r) * t) * Real.exp ((η + r) * t)) *
                (C0 (a - t) - S2 (t, a - t)) := by ring
          _ = η * (C0 (a - t) - S2 (t, a - t) - L2 (t, a - t)) -
              r * L2 (t, a - t) := by rw [hexp_cancel]; ring
  -- Part 4: uniqueness on sector 0 <= a < t
  have hpart4 : ∀ (S I L : ℝ → ℝ → ℝ),
      ContinuousOn (Function.uncurry S) {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} →
      ContinuousOn (Function.uncurry I) {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} →
      ContinuousOn (Function.uncurry L) {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} →
      (∀ t : ℝ, 0 ≤ t → S 0 t = 1 ∧ I 0 t = 0 ∧ L 0 t = 0) →
      (∀ a t : ℝ, 0 < a → a < t →
        DifferentiableAt ℝ (Function.uncurry S) (a, t) ∧
        DifferentiableAt ℝ (Function.uncurry I) (a, t) ∧
        DifferentiableAt ℝ (Function.uncurry L) (a, t) ∧
        SatisfiesPDE lam η r S I L a t) →
      ∀ a t : ℝ, 0 ≤ a → a < t →
        S a t = solS lam S0 a t ∧
        I a t = solI lam η r S0 I0 L0 a t ∧
        L a t = solL lam η r S0 I0 L0 a t := by
    intro S I L hSc hIc hLc hbc hpde a t ha hlt
    let c : ℝ := t - a
    have hc_pos : 0 < c := sub_pos.mpr hlt
    let γ : ℝ → ℝ × ℝ := fun x => (x, c + x)
    have hγ_maps : MapsTo γ (Icc 0 a) {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} := by
      intro x hx
      exact ⟨hx.1, by simp [γ]; linarith⟩
    have hγ_cont : Continuous γ := continuous_id.prodMk (continuous_const.add continuous_id)
    have hs_c : ContinuousOn (fun x => S x (c + x)) (Icc 0 a) :=
      hSc.comp hγ_cont.continuousOn hγ_maps
    have hi_c : ContinuousOn (fun x => I x (c + x)) (Icc 0 a) :=
      hIc.comp hγ_cont.continuousOn hγ_maps
    have hl_c : ContinuousOn (fun x => L x (c + x)) (Icc 0 a) :=
      hLc.comp hγ_cont.continuousOn hγ_maps
    have hφ_c : Continuous (fun x => lam x (c + x)) :=
      hlam_cont.comp hγ_cont
    have hs_d : ∀ x ∈ Ioo 0 a, HasDerivAt (fun s => S s (c + s)) (-lam x (c + x) * S x (c + x)) x := by
      intro x hx
      have h := hpde x (c + x) hx.1 (by linarith)
      have hd := diag_hasDerivAt (F := S) (a0 := 0) (t0 := c) (x := x) (by simpa using h.1)
      have hpde_eq := h.2.2.2.2.2.2.2.2.2.1
      simpa [hpde_eq] using hd
    have hi_d : ∀ x ∈ Ioo 0 a, HasDerivAt (fun s => I s (c + s))
        (lam x (c + x) * S x (c + x) - η * I x (c + x) + r * L x (c + x)) x := by
      intro x hx
      have h := hpde x (c + x) hx.1 (by linarith)
      have hd := diag_hasDerivAt (F := I) (a0 := 0) (t0 := c) (x := x) (by simpa using h.2.1)
      have hpde_eq := h.2.2.2.2.2.2.2.2.2.2.1
      simpa [hpde_eq] using hd
    have hl_d : ∀ x ∈ Ioo 0 a, HasDerivAt (fun s => L s (c + s))
        (η * I x (c + x) - r * L x (c + x)) x := by
      intro x hx
      have h := hpde x (c + x) hx.1 (by linarith)
      have hd := diag_hasDerivAt (F := L) (a0 := 0) (t0 := c) (x := x) (by simpa using h.2.2.1)
      have hpde_eq := h.2.2.2.2.2.2.2.2.2.2.2
      simpa [hpde_eq] using hd
    have huniq := char_ode_uniqueness ha hφ_c hs_c hi_c hl_c hs_d hi_d hl_d
    have hbc0 := hbc c hc_pos.le
    have hca : c + a = t := by simp [c]
    rcases huniq with ⟨hS_eq, hI_eq, hL_eq⟩
    simp only [add_zero, hbc0.1, hbc0.2.1, hbc0.2.2, one_mul, zero_add, hca] at hS_eq hI_eq hL_eq
    have hS_sol : S a t = solS lam S0 a t := by
      rw [hS_eq]; simp [solS, hlt.le, c]
    have hL_sol : L a t = solL lam η r S0 I0 L0 a t := by
      rw [hL_eq]; simp [solL, hlt.le, c]; ring
    have hI_sol : I a t = solI lam η r S0 I0 L0 a t := by
      rw [hI_eq, hS_sol, hL_sol]; simp [solI, hlt.le]
    exact ⟨hS_sol, hI_sol, hL_sol⟩
  -- Part 5: uniqueness on sector 0 <= t < a
  have hpart5 : ∀ (S I L : ℝ → ℝ → ℝ),
      ContinuousOn (Function.uncurry S) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} →
      ContinuousOn (Function.uncurry I) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} →
      ContinuousOn (Function.uncurry L) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} →
      (∀ a : ℝ, 0 < a → S a 0 = S0 a ∧ I a 0 = I0 a ∧ L a 0 = L0 a) →
      (∀ a t : ℝ, 0 < t → t < a →
        DifferentiableAt ℝ (Function.uncurry S) (a, t) ∧
        DifferentiableAt ℝ (Function.uncurry I) (a, t) ∧
        DifferentiableAt ℝ (Function.uncurry L) (a, t) ∧
        SatisfiesPDE lam η r S I L a t) →
      ∀ a t : ℝ, 0 ≤ t → t < a →
        S a t = solS lam S0 a t ∧
        I a t = solI lam η r S0 I0 L0 a t ∧
        L a t = solL lam η r S0 I0 L0 a t := by
    intro S I L hSc hIc hLc hic hpde a t ht hlt
    let c : ℝ := a - t
    have hc_pos : 0 < c := sub_pos.mpr hlt
    let γ : ℝ → ℝ × ℝ := fun x => (c + x, x)
    have hγ_maps : MapsTo γ (Icc 0 t) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} := by
      intro x hx
      exact ⟨hx.1, by simp [γ]; linarith⟩
    have hγ_cont : Continuous γ := (continuous_const.add continuous_id).prodMk continuous_id
    have hs_c : ContinuousOn (fun x => S (c + x) x) (Icc 0 t) :=
      hSc.comp hγ_cont.continuousOn hγ_maps
    have hi_c : ContinuousOn (fun x => I (c + x) x) (Icc 0 t) :=
      hIc.comp hγ_cont.continuousOn hγ_maps
    have hl_c : ContinuousOn (fun x => L (c + x) x) (Icc 0 t) :=
      hLc.comp hγ_cont.continuousOn hγ_maps
    have hφ_c : Continuous (fun x => lam (c + x) x) :=
      hlam_cont.comp hγ_cont
    have hs_d : ∀ x ∈ Ioo 0 t, HasDerivAt (fun s => S (c + s) s) (-lam (c + x) x * S (c + x) x) x := by
      intro x hx
      have h := hpde (c + x) x hx.1 (by linarith)
      have hd := diag_hasDerivAt (F := S) (a0 := c) (t0 := 0) (x := x) (by simpa using h.1)
      have hpde_eq := h.2.2.2.2.2.2.2.2.2.1
      simpa [hpde_eq] using hd
    have hi_d : ∀ x ∈ Ioo 0 t, HasDerivAt (fun s => I (c + s) s)
        (lam (c + x) x * S (c + x) x - η * I (c + x) x + r * L (c + x) x) x := by
      intro x hx
      have h := hpde (c + x) x hx.1 (by linarith)
      have hd := diag_hasDerivAt (F := I) (a0 := c) (t0 := 0) (x := x) (by simpa using h.2.1)
      have hpde_eq := h.2.2.2.2.2.2.2.2.2.2.1
      simpa [hpde_eq] using hd
    have hl_d : ∀ x ∈ Ioo 0 t, HasDerivAt (fun s => L (c + s) s)
        (η * I (c + x) x - r * L (c + x) x) x := by
      intro x hx
      have h := hpde (c + x) x hx.1 (by linarith)
      have hd := diag_hasDerivAt (F := L) (a0 := c) (t0 := 0) (x := x) (by simpa using h.2.2.1)
      have hpde_eq := h.2.2.2.2.2.2.2.2.2.2.2
      simpa [hpde_eq] using hd
    have huniq := char_ode_uniqueness ht hφ_c hs_c hi_c hl_c hs_d hi_d hl_d
    have hic0 := hic c hc_pos
    have hct : c + t = a := by simp [c]
    rcases huniq with ⟨hS_eq, hI_eq, hL_eq⟩
    simp only [add_zero, hic0.1, hic0.2.1, hic0.2.2, hct] at hS_eq hI_eq hL_eq
    have hna : ¬ (a ≤ t) := not_le.mpr hlt
    have hS_sol : S a t = solS lam S0 a t := by
      rw [hS_eq]; simp [solS, hna, c]
    have hL_sol : L a t = solL lam η r S0 I0 L0 a t := by
      rw [hL_eq]; simp [solL, hna, c]
    have hI_sol : I a t = solI lam η r S0 I0 L0 a t := by
      rw [hI_eq, hS_sol, hL_sol]; simp [solI, hna, c]
    exact ⟨hS_sol, hI_sol, hL_sol⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩
