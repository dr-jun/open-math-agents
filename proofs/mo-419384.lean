import OMAStatements.S_mo_419384
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Normed.Module.Connected

open scoped BigOperators
open Complex Real MeasureTheory Set Filter Topology

namespace MO419384

/-! ### Part 1: Elementary helpers & Case A (`2 * M ≤ s.re`) -/

lemma norm_cpow_neg_of_pos {r : ℝ} (hr : 0 < r) (s : ℂ) :
    ‖(r : ℂ) ^ (-s)‖ = r ^ (-s.re) := by
  rw [norm_cpow_eq_rpow_re_of_pos hr, neg_re]

lemma norm_cpow_one_sub_of_pos {r : ℝ} (hr : 0 < r) (s : ℂ) :
    ‖(r : ℂ) ^ (1 - s)‖ = r ^ (1 - s.re) := by
  rw [norm_cpow_eq_rpow_re_of_pos hr, sub_re, one_re]

lemma summable_nat_add_one_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ((n : ℂ) + 1) ^ (-s)) := by
  have hnorm : Summable (fun n : ℕ => ‖((n : ℂ) + 1) ^ (-s)‖) := by
    have heq : (fun n : ℕ => ‖((n : ℂ) + 1) ^ (-s)‖) =
        fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ s.re)⁻¹ := by
      ext n
      have hc : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, norm_cpow_neg_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)),
        Real.rpow_neg (by positivity)]
    rw [heq]
    exact (Real.summable_nat_rpow_inv.mpr hs).comp_injective Nat.succ_injective
  exact hnorm.of_norm

lemma sum_Icc_one_eq_sum_range (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), Finset.sum_range_succ, ih]

lemma riemannZeta_sub_sum_Icc_eq_tsum {s : ℂ} (hs : 1 < s.re) (N : ℕ) :
    riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
      ∑' k : ℕ, ((k : ℂ) + (N : ℂ) + 1) ^ (-s) := by
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have h1 : (∑' n : ℕ, 1 / (n + 1 : ℂ) ^ s) = ∑' n : ℕ, ((n + 1 : ℂ) ^ (-s)) :=
    tsum_congr fun n => by rw [cpow_neg, one_div]
  have hsplit := (summable_nat_add_one_cpow_neg hs).sum_add_tsum_nat_add N
  rw [hzeta, h1, ← hsplit, sum_Icc_one_eq_sum_range]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [add_sub_cancel_left]

lemma hasDerivAt_neg_add_rpow_div {M σ : ℝ} (hM : 0 < M) (hσ : 1 < σ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun u : ℝ => -(u + M) ^ (1 - σ) / (σ - 1)) ((t + M) ^ (-σ)) t := by
  have htM : t + M ≠ 0 := (add_pos_of_nonneg_of_pos ht hM).ne'
  have hd1 : HasDerivAt (fun u : ℝ => u + M) 1 t := (hasDerivAt_id t).add_const M
  have hd2 := ((hd1.rpow_const (Or.inl htM) (p := 1 - σ)).neg).div_const (σ - 1)
  have hval : -(1 * (1 - σ) * (t + M) ^ (1 - σ - 1)) / (σ - 1) = (t + M) ^ (-σ) := by
    rw [show 1 - σ - 1 = -σ by ring]
    have hσ0 : σ - 1 ≠ 0 := (sub_pos.mpr hσ).ne'
    field_simp [hσ0]
    ring
  rw [hval] at hd2
  exact hd2

lemma integrableOn_Ioi_add_rpow_neg {M σ : ℝ} (hM : 0 < M) (hσ : 1 < σ) :
    IntegrableOn (fun t : ℝ => (t + M) ^ (-σ)) (Ioi 0) := by
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have htend : Tendsto (fun u : ℝ => -(u + M) ^ (1 - σ) / (σ - 1)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -0 / (σ - 1) by ring]
    have ht0 : Tendsto (fun u : ℝ => u + M) atTop atTop :=
      tendsto_atTop_add_const_right atTop M tendsto_id
    exact (((tendsto_rpow_neg_atTop hσ1).comp ht0).congr'
      (Eventually.of_forall fun u => by simp [neg_sub])).neg.div_const _
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun t ht => hasDerivAt_neg_add_rpow_div hM hσ ht)
    (fun t ht => rpow_nonneg (add_pos_of_nonneg_of_pos ht.le hM).le _) htend

lemma integral_Ioi_add_rpow_neg {M σ : ℝ} (hM : 0 < M) (hσ : 1 < σ) :
    ∫ t in Ioi (0 : ℝ), (t + M) ^ (-σ) = M ^ (1 - σ) / (σ - 1) := by
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have hcont : ContinuousWithinAt (fun u : ℝ => -(u + M) ^ (1 - σ) / (σ - 1)) (Ici 0) 0 := by
    have hc1 : ContinuousAt (fun u : ℝ => (u + M) ^ (1 - σ)) 0 :=
      ContinuousAt.rpow (continuousAt_id.add continuousAt_const) continuousAt_const
        (Or.inl (by simp [hM.ne']))
    exact ((hc1.neg).div_const _).continuousWithinAt
  have htend : Tendsto (fun u : ℝ => -(u + M) ^ (1 - σ) / (σ - 1)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -0 / (σ - 1) by ring]
    have ht0 : Tendsto (fun u : ℝ => u + M) atTop atTop :=
      tendsto_atTop_add_const_right atTop M tendsto_id
    exact (((tendsto_rpow_neg_atTop hσ1).comp ht0).congr'
      (Eventually.of_forall fun u => by simp [neg_sub])).neg.div_const _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun t ht => hasDerivAt_neg_add_rpow_div hM hσ ht.le)
    (integrableOn_Ioi_add_rpow_neg hM hσ) htend]
  simp only [zero_add]
  ring

lemma norm_zeta_sub_prefix_le_of_two_mul_le {x : ℝ} (hx : 1 ≤ x) {s : ℂ}
    (hs : 2 * ((⌊x⌋₊ : ℝ) + 1) ≤ s.re) :
    ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℂ) ^ (-s) -
        (x : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 6 * x ^ (-s.re) := by
  set N : ℕ := ⌊x⌋₊
  set M : ℝ := (N : ℝ) + 1
  have hMx : x < M := Nat.lt_floor_add_one x
  have hM1 : 1 < M := lt_of_le_of_lt hx hMx
  have hMpos : 0 < M := lt_trans zero_lt_one hM1
  have hsre1 : 1 < s.re := by linarith
  have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hσ_sub_pos : 0 < s.re - 1 := by linarith
  have hMσ : M ^ (-s.re) ≤ x ^ (-s.re) :=
    rpow_le_rpow_of_nonpos hxp hMx.le (by linarith)
  have hMdiv : M / (s.re - 1) ≤ 1 := by
    rw [div_le_one hσ_sub_pos]
    linarith
  have htail_eq := riemannZeta_sub_sum_Icc_eq_tsum hsre1 N
  have hs_tail : Summable (fun k : ℕ => ‖((k : ℂ) + (N : ℂ) + 1) ^ (-s)‖) := by
    have h1 := (summable_nat_add_one_cpow_neg hsre1).norm
    have h2 : Summable (fun k : ℕ => ‖((↑(k + N) : ℂ) + 1) ^ (-s)‖) :=
      h1.comp_injective (fun a b (hab : a + N = b + N) => by omega)
    refine h2.congr fun k => ?_
    push_cast; ring_nf
  have hanti : AntitoneOn (fun t : ℝ => (t + M) ^ (-s.re)) (Ici 0) := by
    intro a ha b hb hab
    exact rpow_le_rpow_of_nonpos (add_pos_of_nonneg_of_pos ha hMpos) (by linarith) (by linarith)
  have h_sum_cmp := hanti.tsum_le_integral (integrableOn_Ioi_add_rpow_neg hMpos hsre1)
    (fun t ht => rpow_nonneg (add_pos_of_nonneg_of_pos ht.le hMpos).le _)
  rw [zero_add, integral_Ioi_add_rpow_neg hMpos hsre1] at h_sum_cmp
  have htail_bound : ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤
      2 * x ^ (-s.re) := by
    calc ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖
        = ‖∑' k : ℕ, ((k : ℂ) + (N : ℂ) + 1) ^ (-s)‖ := by rw [htail_eq]
      _ ≤ ∑' k : ℕ, ‖((k : ℂ) + (N : ℂ) + 1) ^ (-s)‖ := norm_tsum_le_tsum_norm hs_tail
      _ = ∑' k : ℕ, ((k : ℝ) + M) ^ (-s.re) := by
          refine tsum_congr fun k => ?_
          have hcm : (k : ℂ) + (N : ℂ) + 1 = (((k : ℝ) + M : ℝ) : ℂ) := by push_cast [M]; ring
          rw [hcm]
          exact norm_cpow_neg_of_pos (by positivity) s
      _ ≤ M ^ (-s.re) + M ^ (1 - s.re) / (s.re - 1) := h_sum_cmp
      _ = (1 + M / (s.re - 1)) * M ^ (-s.re) := by
          rw [show (1 - s.re : ℝ) = 1 + (-s.re) by ring, Real.rpow_add hMpos, Real.rpow_one]
          ring
      _ ≤ 2 * M ^ (-s.re) := by gcongr; linarith
      _ ≤ 2 * x ^ (-s.re) := by gcongr
  have hterm_bound : ‖(x : ℂ) ^ (1 - s) / (s - 1)‖ ≤ x ^ (-s.re) := by
    have hs1_norm : s.re - 1 ≤ ‖s - 1‖ := by
      rw [show s.re - 1 = (s - 1).re by simp]
      exact Complex.re_le_norm (s - 1)
    calc ‖(x : ℂ) ^ (1 - s) / (s - 1)‖
        = x ^ (1 - s.re) / ‖s - 1‖ := by rw [norm_div, norm_cpow_one_sub_of_pos hxp s]
      _ ≤ x ^ (1 - s.re) / (s.re - 1) := by gcongr
      _ = (x / (s.re - 1)) * x ^ (-s.re) := by
          rw [show (1 - s.re : ℝ) = 1 + (-s.re) by ring, Real.rpow_add hxp, Real.rpow_one]
          ring
      _ ≤ (M / (s.re - 1)) * x ^ (-s.re) := by gcongr
      _ ≤ 1 * x ^ (-s.re) := by gcongr
      _ = x ^ (-s.re) := one_mul _
  calc ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) - (x : ℂ) ^ (1 - s) / (s - 1)‖
      ≤ ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ +
          ‖(x : ℂ) ^ (1 - s) / (s - 1)‖ := norm_sub_le _ _
    _ ≤ 2 * x ^ (-s.re) + x ^ (-s.re) := add_le_add htail_bound hterm_bound
    _ ≤ 6 * x ^ (-s.re) := by
          have : 0 ≤ x ^ (-s.re) := rpow_nonneg hxp.le _
          linarith

/-! ### Part 2a: Complex Laplace transform of `t^(s - 1)` on `{w | 0 < w.re}` -/

lemma integrableOn_real_rpow_mul_exp_neg {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * Real.exp (-r * t)) (Ioi 0) := by
  have hg := Real.GammaIntegral_convergent hσ
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(r * t)) * (r * t) ^ (σ - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u) * u ^ (σ - 1)) 0 hr).mpr (by simpa [mul_zero] using hg)
  have h2 : IntegrableOn (fun t : ℝ => r ^ (1 - σ) * (Real.exp (-(r * t)) * (r * t) ^ (σ - 1))) (Ioi 0) :=
    h1.const_mul (r ^ (1 - σ))
  refine h2.congr_fun (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.mul_rpow hr.le ht.le]
  have hrp : r ^ (1 - σ) * r ^ (σ - 1) = 1 := by
    rw [← Real.rpow_add hr]; norm_num
  have hneg : -(r * t) = -r * t := by ring
  calc r ^ (1 - σ) * (Real.exp (-(r * t)) * (r ^ (σ - 1) * t ^ (σ - 1)))
      = (r ^ (1 - σ) * r ^ (σ - 1)) * (t ^ (σ - 1) * Real.exp (-(r * t))) := by ring
    _ = t ^ (σ - 1) * Real.exp (-r * t) := by rw [hrp, one_mul, hneg]

lemma integrableOn_cpow_mul_cexp_neg {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-w * (t : ℂ))) (Ioi 0) := by
  have hreal := integrableOn_real_rpow_mul_exp_neg hs hw
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-w * (t : ℂ))) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t (ht : 0 < t)
    refine ContinuousWithinAt.mul ?_ ?_
    · exact (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht.ne')).continuousWithinAt
    · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousWithinAt
  refine Integrable.mono' hreal.norm hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Complex.norm_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re,
    Complex.norm_exp, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), neg_mul]

lemma differentiableOn_laplace_cpow {s : ℂ} (hs : 0 < s.re) :
    DifferentiableOn ℂ
      (fun w : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-w * (t : ℂ)))
      {w : ℂ | 0 < w.re} := by
  intro w₀ hw₀
  set ε : ℝ := w₀.re / 2
  have hε : 0 < ε := half_pos hw₀
  let F : ℂ → ℝ → ℂ := fun w t => (t : ℂ) ^ (s - 1) * Complex.exp (-w * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w t => (t : ℂ) ^ (s - 1) * (-(t : ℂ) * Complex.exp (-w * (t : ℂ)))
  let bound : ℝ → ℝ := fun t => t ^ ((s + 1).re - 1) * Real.exp (-ε * t)
  have h_ball_re : ∀ w ∈ Metric.ball w₀ ε, ε < w.re := by
    intro w hw
    have h1 : ‖w - w₀‖ < ε := mem_ball_iff_norm.mp hw
    have h2 : |w.re - w₀.re| ≤ ‖w - w₀‖ := Complex.abs_re_le_norm (w - w₀)
    have h3 : -(w.re - w₀.re) ≤ |w.re - w₀.re| := neg_le_abs _
    linarith [show w₀.re = 2 * ε by ring]
  have hF_meas : ∀ᶠ w in 𝓝 w₀,
      AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) := by
    filter_upwards [Metric.ball_mem_nhds w₀ hε] with w hw
    exact (integrableOn_cpow_mul_cexp_neg hs (hε.trans (h_ball_re w hw))).aestronglyMeasurable
  have hF_int : IntegrableOn (F w₀) (Ioi 0) :=
    integrableOn_cpow_mul_cexp_neg hs hw₀
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have hb_int : IntegrableOn bound (Ioi 0) :=
    integrableOn_real_rpow_mul_exp_neg hs1 hε
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t (ht : 0 < t)
    refine ContinuousWithinAt.mul
      (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht.ne')).continuousWithinAt ?_
    exact (Continuous.continuousWithinAt (by fun_prop))
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ w ∈ Metric.ball w₀ ε, ‖F' w t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
    have hwr : ε < w.re := h_ball_re w hw
    dsimp only [F', bound]
    rw [Complex.norm_mul, Complex.norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos ht,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_exp, neg_mul, neg_re,
      mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    have h1 : t ^ (s - 1).re * (t * Real.exp (-(w.re * t))) =
        t ^ ((s + 1).re - 1) * Real.exp (-w.re * t) := by
      have hpow : t ^ (s - 1).re * t = t ^ ((s + 1).re - 1) := by
        rw [sub_re, one_re, add_re, one_re, add_sub_cancel_right, ← Real.rpow_add_one ht.ne']
        ring_nf
      rw [← mul_assoc, hpow, neg_mul]
    rw [h1]
    gcongr
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ w ∈ Metric.ball w₀ ε,
      HasDerivAt (fun z => F z t) (F' w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
    dsimp only [F, F']
    have hd1 : HasDerivAt (fun z : ℂ => -z * (t : ℂ)) (-(t : ℂ)) w := by
      simpa using ((hasDerivAt_id w).neg.mul_const (t : ℂ))
    have hd2 : HasDerivAt (fun z : ℂ => Complex.exp (-z * (t : ℂ)))
        (Complex.exp (-w * (t : ℂ)) * -(t : ℂ)) w := hd1.cexp
    simpa [mul_comm (-(t : ℂ))] using hd2.const_mul ((t : ℂ) ^ (s - 1))
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hε)
    hF_meas hF_int hF'_meas h_bound hb_int h_diff
  exact hres.2.differentiableAt.differentiableWithinAt

lemma integral_cpow_mul_cexp_neg_mul_Ioi {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-w * (t : ℂ)) =
      w ^ (-s) * Complex.Gamma s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      change 0 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
      change 0 < x.re at hx
      change 0 < y.re at hy
      rcases ha.eq_or_lt with rfl | ha'
      · simp at hab; subst hab; simpa using hy
      · nlinarith [mul_pos ha' hx, mul_nonneg hb hy.le]
    exact hconv.isPreconnected
  have hf1 : AnalyticOnNhd ℂ
      (fun z : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-z * (t : ℂ))) U :=
    (differentiableOn_laplace_cpow hs).analyticOnNhd hU_open
  have hf2 : AnalyticOnNhd ℂ (fun z : ℂ => z ^ (-s) * Complex.Gamma s) U := by
    refine (DifferentiableOn.analyticOnNhd ?_ hU_open)
    intro z hz
    have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
    exact ((DifferentiableAt.cpow differentiableAt_id (differentiableAt_const (-s))
      hslit).mul_const _).differentiableWithinAt
  have h1mem : (1 : ℂ) ∈ U := by simp [U]
  have htend : Tendsto (fun r : ℝ => (1 + r : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun r : ℝ => (1 + (r : ℂ))) 0 :=
        continuousAt_const.add Complex.continuous_ofReal.continuousAt
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      intro heq
      have := congr_arg Complex.re heq
      simp at this
      linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-z * (t : ℂ))) =
        z ^ (-s) * Complex.Gamma s := by
    refine htend.frequently ?_
    refine (eventually_nhdsWithin_of_forall fun r (hr : r ∈ Ioi (0 : ℝ)) => ?_).frequently
    have hr1 : 0 < 1 + r := by linarith [mem_Ioi.mp hr]
    have heq := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr1
    have hcast : (1 + (r : ℂ)) = ((1 + r : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    have hinv_cpow : (1 / ((1 + r : ℝ) : ℂ)) ^ s = ((1 + r : ℝ) : ℂ) ^ (-s) := by
      have hne : Complex.arg ((1 + r : ℝ) : ℂ) ≠ Real.pi := by
        rw [arg_ofReal_of_nonneg hr1.le]; exact Real.pi_ne_zero.symm
      rw [one_div, inv_cpow _ _ hne, cpow_neg]
    rw [hinv_cpow] at heq
    refine Eq.trans ?_ heq
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [neg_mul]
  exact hf1.eqOn_of_preconnected_of_frequently_eq hf2 hU_pre h1mem hfreq hw

/-! ### Part 2b: Inner y-integral identity (`2 * ∫_0^∞ sin(yt)/(exp(2π y)-1) dy = ...`) -/

lemma integral_sin_mul_exp_neg_Ioi {a b : ℝ} (ha : 0 < a) :
    ∫ y in Ioi (0 : ℝ), Real.sin (b * y) * Real.exp (-a * y) = b / (a ^ 2 + b ^ 2) := by
  let F : ℝ → ℝ := fun y => -Real.exp (-a * y) * (a * Real.sin (b * y) + b * Real.cos (b * y)) / (a ^ 2 + b ^ 2)
  have hden : 0 < a ^ 2 + b ^ 2 := by positivity
  have hderiv : ∀ y : ℝ, HasDerivAt F (Real.sin (b * y) * Real.exp (-a * y)) y := by
    intro y
    have hd1 : HasDerivAt (fun t => Real.exp (-a * t)) (-a * Real.exp (-a * y)) y := by
      simpa [mul_comm] using (((hasDerivAt_id y).const_mul (-a)).exp)
    have hd2 : HasDerivAt (fun u => a * Real.sin (b * u) + b * Real.cos (b * u))
        (a * (Real.cos (b * y) * b) + b * (-Real.sin (b * y) * b)) y := by
      have hs := (Real.hasDerivAt_sin (b * y)).comp y (by simpa using (hasDerivAt_id y).const_mul b)
      have hc := (Real.hasDerivAt_cos (b * y)).comp y (by simpa using (hasDerivAt_id y).const_mul b)
      have hadd := (hs.const_mul a).add (hc.const_mul b)
      exact hadd
    have hd : HasDerivAt F
        ((-(-a * Real.exp (-a * y)) * (a * Real.sin (b * y) + b * Real.cos (b * y)) +
          -Real.exp (-a * y) * (a * (Real.cos (b * y) * b) + b * (-Real.sin (b * y) * b))) /
          (a ^ 2 + b ^ 2)) y :=
      ((hd1.neg.mul hd2).div_const (a ^ 2 + b ^ 2))
    refine hd.congr_deriv ?_
    have ha' : a ^ 2 + b ^ 2 ≠ 0 := hden.ne'
    field_simp [ha']
    ring
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    have : Continuous F := by unfold F; fun_prop
    exact this.continuousWithinAt
  have htend : Tendsto F atTop (𝓝 0) := by
    have hnorm : ∀ y : ℝ, |F y| ≤ ((a + |b|) / (a ^ 2 + b ^ 2)) * Real.exp (-a * y) := by
      intro y
      dsimp only [F]
      rw [abs_div, abs_of_pos hden, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), div_mul_eq_mul_div,
        mul_comm _ (Real.exp (-a * y))]
      gcongr
      calc |a * Real.sin (b * y) + b * Real.cos (b * y)|
          ≤ |a * Real.sin (b * y)| + |b * Real.cos (b * y)| := abs_add_le _ _
        _ = a * |Real.sin (b * y)| + |b| * |Real.cos (b * y)| := by
            rw [abs_mul, abs_mul, abs_of_pos ha]
        _ ≤ a * 1 + |b| * 1 := by gcongr; exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _
        _ = a + |b| := by ring
    have hexp : Tendsto (fun y : ℝ => ((a + |b|) / (a ^ 2 + b ^ 2)) * Real.exp (-a * y)) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ((a + |b|) / (a ^ 2 + b ^ 2)) * 0 by ring]
      exact (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).const_mul _
    exact squeeze_zero_norm' (Eventually.of_forall hnorm) hexp
  have hint : IntegrableOn (fun y : ℝ => Real.sin (b * y) * Real.exp (-a * y)) (Ioi 0) := by
    have hexp : IntegrableOn (fun y : ℝ => Real.exp (-a * y)) (Ioi 0) := by
      have hcomp := (integrableOn_Ioi_comp_mul_left_iff (fun u => Real.exp (-u)) 0 ha).mpr
        (by simpa [mul_zero] using integrableOn_exp_neg_Ioi 0)
      exact hcomp.congr_fun (fun y _ => by simp [neg_mul]) measurableSet_Ioi
    refine hexp.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun y _ => hderiv y) hint htend]
  dsimp only [F]
  simp only [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_add]
  ring

lemma cot_series_exp_real {t : ℝ} (ht : 0 < t) :
    1 / (Real.exp t - 1) + 1 / 2 - 1 / t =
      ∑' k : ℕ, 2 * t / (t ^ 2 + (2 * Real.pi * ((k : ℝ) + 1)) ^ 2) := by
  let z : ℂ := Complex.I * (t / (2 * Real.pi))
  have hz_im : 0 < z.im := by
    simp only [z, mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_div, ofReal_re]
    positivity
  have hz_uhp : z ∈ UpperHalfPlane.upperHalfPlaneSet := hz_im
  have hz_int : z ∈ integerComplement := UpperHalfPlane.coe_mem_integerComplement ⟨z, hz_im⟩
  have hml := cot_series_rep' hz_int
  have hexp := Complex.cot_pi_eq_exp_ratio z
  have h2pi_z : 2 * Real.pi * Complex.I * z = -(t : ℂ) := by
    simp only [z]
    have hpi0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi0]
    rw [Complex.I_sq]
    ring
  have h1 : (Real.pi : ℂ) * Complex.cot (Real.pi * z) =
      -(Real.pi : ℂ) * Complex.I * (1 + 2 / (Complex.exp t - 1)) := by
    rw [hexp, h2pi_z]
    have he1 : 1 - Complex.exp (-(t : ℂ)) ≠ 0 := by
      intro h
      have hre : Complex.exp (-(t : ℂ)) = 1 := sub_eq_zero.mp h |>.symm
      have hnorm : Real.exp (-t) = 1 := by
        simpa [← ofReal_neg, Complex.norm_exp, neg_re, ofReal_re] using congr_arg norm hre
      have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have he2 : Complex.exp (t : ℂ) - 1 ≠ 0 := by
      intro h
      have hre : Complex.exp (t : ℂ) = 1 := sub_eq_zero.mp h
      have hnorm : Real.exp t = 1 := by
        simpa [Complex.norm_exp, ofReal_re] using congr_arg norm hre
      have : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
      linarith
    have h_rel : (Complex.exp (-(t : ℂ)) + 1) / (1 - Complex.exp (-(t : ℂ))) =
        1 + 2 / (Complex.exp (t : ℂ) - 1) := by
      have he1' : 1 - (Complex.exp (t : ℂ))⁻¹ ≠ 0 := by simpa [Complex.exp_neg] using he1
      rw [Complex.exp_neg]
      field_simp [he1', he2, Complex.exp_ne_zero (t : ℂ)]
      ring
    rw [mul_div_assoc', mul_comm Complex.I (1 - Complex.exp (-(t : ℂ))), ← div_div, div_I]
    calc -((Real.pi : ℂ) * (Complex.exp (-(t : ℂ)) + 1) / (1 - Complex.exp (-(t : ℂ))) * Complex.I)
        = -(Real.pi : ℂ) * Complex.I * ((Complex.exp (-(t : ℂ)) + 1) / (1 - Complex.exp (-(t : ℂ)))) := by ring
      _ = -(Real.pi : ℂ) * Complex.I * (1 + 2 / (Complex.exp (t : ℂ) - 1)) := by rw [h_rel]
  have hinv_z : 1 / z = -2 * Real.pi * Complex.I / t := by
    simp only [z]
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hpi0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [ht0, hpi0, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  have hterm : ∀ k : ℕ, 1 / (z - ((k : ℂ) + 1)) + 1 / (z + ((k : ℂ) + 1)) =
      -2 * Real.pi * Complex.I * (2 * (t : ℂ) / ((t : ℂ) ^ 2 + (2 * Real.pi * ((k : ℂ) + 1)) ^ 2)) := by
    intro k
    have hk_ne1 : z - ((k : ℂ) + 1) ≠ 0 := by
      intro h; have := congr_arg Complex.im h; simp at this; linarith
    have hk_ne2 : z + ((k : ℂ) + 1) ≠ 0 := by
      intro h; have := congr_arg Complex.im h; simp at this; linarith
    have hk_den : (t : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * ((k : ℂ) + 1)) ^ 2 ≠ 0 := by
      have : 0 < t ^ 2 + (2 * Real.pi * ((k : ℝ) + 1)) ^ 2 := by positivity
      exact_mod_cast this.ne'
    simp only [z]
    have hpi0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have h1n : Complex.I * ((t : ℂ) / (2 * Real.pi)) - ((k : ℂ) + 1) ≠ 0 := hk_ne1
    have h2n : Complex.I * ((t : ℂ) / (2 * Real.pi)) + ((k : ℂ) + 1) ≠ 0 := hk_ne2
    rw [one_div_add_one_div h1n h2n]
    have hden_eq : (Complex.I * ((t : ℂ) / (2 * Real.pi)) - ((k : ℂ) + 1)) *
        (Complex.I * ((t : ℂ) / (2 * Real.pi)) + ((k : ℂ) + 1)) =
        -(((t : ℂ) ^ 2 + (2 * Real.pi * ((k : ℂ) + 1)) ^ 2) / (2 * Real.pi) ^ 2) := by
      field_simp [hpi0]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hden_eq]
    field_simp [hk_den, hpi0]
    ring
  rw [h1, hinv_z] at hml
  have hml' : -(2 * Real.pi * Complex.I) * (1 / (Complex.exp (t : ℂ) - 1) + 1 / 2 - 1 / (t : ℂ)) =
      -(2 * Real.pi * Complex.I) * ∑' k : ℕ, (2 * (t : ℂ) / ((t : ℂ) ^ 2 + (2 * Real.pi * ((k : ℂ) + 1)) ^ 2)) := by
    calc -(2 * Real.pi * Complex.I) * (1 / (Complex.exp (t : ℂ) - 1) + 1 / 2 - 1 / (t : ℂ))
        = -(Real.pi : ℂ) * Complex.I * (1 + 2 / (Complex.exp (t : ℂ) - 1)) - (-2 * Real.pi * Complex.I / (t : ℂ)) := by ring
      _ = ∑' k : ℕ, (1 / (z - ((k : ℂ) + 1)) + 1 / (z + ((k : ℂ) + 1))) := hml
      _ = ∑' k : ℕ, (-(2 * Real.pi * Complex.I) * (2 * (t : ℂ) / ((t : ℂ) ^ 2 + (2 * Real.pi * ((k : ℂ) + 1)) ^ 2))) := by
          refine tsum_congr fun k => ?_; rw [hterm k]; ring
      _ = -(2 * Real.pi * Complex.I) * ∑' k : ℕ, (2 * (t : ℂ) / ((t : ℂ) ^ 2 + (2 * Real.pi * ((k : ℂ) + 1)) ^ 2)) := by
          rw [← tsum_mul_left]
  have hpiI : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hC := mul_left_cancel₀ hpiI hml'
  rw [← Complex.ofReal_inj]
  push_cast
  simpa only [← ofReal_exp, ← ofReal_tsum] using hC

lemma integral_sin_div_exp_sub_one_Ioi {t : ℝ} (ht : 0 < t) :
    2 * ∫ y in Ioi (0 : ℝ), Real.sin (y * t) / (Real.exp (2 * Real.pi * y) - 1) =
      1 / (Real.exp t - 1) + 1 / 2 - 1 / t := by
  let F : ℕ → ℝ → ℝ := fun k y =>
    2 * (Real.sin (t * y) * Real.exp (-(2 * Real.pi * ((k : ℝ) + 1)) * y))
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioi 0) := by
    intro k
    have ha : 0 < 2 * Real.pi * ((k : ℝ) + 1) := by positivity
    have hexp : IntegrableOn (fun y : ℝ => Real.exp (-(2 * Real.pi * ((k : ℝ) + 1)) * y)) (Ioi 0) := by
      have hcomp := (integrableOn_Ioi_comp_mul_left_iff (fun u => Real.exp (-u)) 0 ha).mpr
        (by simpa [mul_zero] using integrableOn_exp_neg_Ioi 0)
      exact hcomp.congr_fun (fun y _ => by simp [neg_mul]) measurableSet_Ioi
    refine (hexp.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_).const_mul 2
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have h_sum_int : Summable (fun k : ℕ => ∫ y in Ioi (0 : ℝ), ‖F k y‖) := by
    have hb : ∀ k : ℕ, ∫ y in Ioi (0 : ℝ), ‖F k y‖ ≤
        2 * t / (2 * Real.pi * ((k : ℝ) + 1)) ^ 2 := by
      intro k
      have ha : 0 < 2 * Real.pi * ((k : ℝ) + 1) := by positivity
      have h_lin : IntegrableOn (fun y : ℝ => 2 * t * (y * Real.exp (-(2 * Real.pi * ((k : ℝ) + 1)) * y))) (Ioi 0) := by
        have hreal : IntegrableOn (fun y : ℝ => y ^ ((2 : ℝ) - 1) * Real.exp (-(2 * Real.pi * ((k : ℝ) + 1)) * y)) (Ioi 0) :=
          integrableOn_real_rpow_mul_exp_neg (by norm_num) ha
        have hreal2 : IntegrableOn (fun y : ℝ => 2 * t * (y ^ ((2 : ℝ) - 1) * Real.exp (-(2 * Real.pi * ((k : ℝ) + 1)) * y))) (Ioi 0) :=
          hreal.const_mul (2 * t)
        exact hreal2.congr_fun (fun y _ => by
          dsimp only; rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]) measurableSet_Ioi
      refine le_trans (setIntegral_mono_on (hF_int k).norm h_lin measurableSet_Ioi fun y hy => ?_) ?_
      · rw [mem_Ioi] at hy
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hsin : |Real.sin (t * y)| ≤ t * y :=
          (Real.abs_sin_le_abs).trans (by rw [abs_of_pos (mul_pos ht hy)])
        calc 2 * (|Real.sin (t * y)| * Real.exp (-(2 * Real.pi * ((k : ℝ) + 1)) * y))
            ≤ 2 * ((t * y) * Real.exp (-(2 * Real.pi * ((k : ℝ) + 1)) * y)) := by gcongr
          _ = 2 * t * (y * Real.exp (-(2 * Real.pi * ((k : ℝ) + 1)) * y)) := by ring
      · rw [integral_const_mul]
        have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) ha
        have hgam : Real.Gamma 2 = 1 := by
          have : (2 : ℝ) = (1 : ℕ) + 1 := by norm_num
          rw [this, Real.Gamma_nat_eq_factorial]; simp
        have heq : ∫ y in Ioi (0 : ℝ), y * Real.exp (-(2 * Real.pi * ((k : ℝ) + 1)) * y) =
            ((2 * Real.pi * ((k : ℝ) + 1)) ^ 2)⁻¹ := by
          calc ∫ y in Ioi (0 : ℝ), y * Real.exp (-(2 * Real.pi * ((k : ℝ) + 1)) * y)
              = ∫ y in Ioi (0 : ℝ), y ^ ((2 : ℝ) - 1) * Real.exp (-(2 * Real.pi * ((k : ℝ) + 1) * y)) := by
                  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
                  rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, neg_mul]
            _ = (1 / (2 * Real.pi * ((k : ℝ) + 1))) ^ (2 : ℝ) * Real.Gamma 2 := hg
            _ = ((2 * Real.pi * ((k : ℝ) + 1)) ^ 2)⁻¹ := by
                  rw [hgam, mul_one, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, one_div, inv_pow]
        rw [heq, div_eq_mul_inv]
    have hsum_k : Summable (fun k : ℕ => 2 * t / (2 * Real.pi * ((k : ℝ) + 1)) ^ 2) := by
      have hs := (Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective
      refine (hs.mul_left (2 * t / (2 * Real.pi) ^ 2)).congr fun k => ?_
      dsimp only [Function.comp_def]
      push_cast
      have hpi0 : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
      have hk0 : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      field_simp [hpi0, hk0]
    exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hb hsum_k
  have htsum := integral_tsum_of_summable_integral_norm hF_int h_sum_int
  have h_ptwise : ∀ y ∈ Ioi (0 : ℝ),
      ∑' k : ℕ, F k y = 2 * (Real.sin (y * t) / (Real.exp (2 * Real.pi * y) - 1)) := by
    intro y hy
    rw [mem_Ioi] at hy
    have h2piy : 0 < 2 * Real.pi * y := by positivity
    have hlt1 : Real.exp (-(2 * Real.pi * y)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeo : HasSum (fun k : ℕ => Real.exp (-(2 * Real.pi * y)) ^ k)
        (1 - Real.exp (-(2 * Real.pi * y)))⁻¹ :=
      hasSum_geometric_of_lt_one (Real.exp_pos _).le hlt1
    have hF_eq : ∀ k : ℕ, F k y =
        (2 * Real.sin (t * y) * Real.exp (-(2 * Real.pi * y))) * Real.exp (-(2 * Real.pi * y)) ^ k := by
      intro k
      dsimp only [F]
      have hexp : Real.exp (-(2 * Real.pi * ((k : ℝ) + 1)) * y) =
          Real.exp (-(2 * Real.pi * y)) * Real.exp (-(2 * Real.pi * y)) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    simp_rw [hF_eq, tsum_mul_left, hgeo.tsum_eq]
    have hrel : Real.exp (-(2 * Real.pi * y)) * (1 - Real.exp (-(2 * Real.pi * y)))⁻¹ =
        (Real.exp (2 * Real.pi * y) - 1)⁻¹ := by
      rw [Real.exp_neg]
      have hne1 : 1 - (Real.exp (2 * Real.pi * y))⁻¹ ≠ 0 := by
        rw [sub_ne_zero]; exact ne_of_gt (by simpa [Real.exp_neg] using hlt1)
      have hne2 : Real.exp (2 * Real.pi * y) - 1 ≠ 0 :=
        ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr h2piy))
      field_simp [hne1, hne2, (Real.exp_pos (2 * Real.pi * y)).ne']
    rw [mul_assoc, mul_assoc, hrel, mul_comm y t, div_eq_mul_inv]
  have h_lhs : ∫ y in Ioi (0 : ℝ), ∑' k : ℕ, F k y =
      2 * ∫ y in Ioi (0 : ℝ), Real.sin (y * t) / (Real.exp (2 * Real.pi * y) - 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi h_ptwise, integral_const_mul]
  have h_rhs : ∑' k : ℕ, ∫ y in Ioi (0 : ℝ), F k y =
      ∑' k : ℕ, 2 * t / (t ^ 2 + (2 * Real.pi * ((k : ℝ) + 1)) ^ 2) := by
    refine tsum_congr fun k => ?_
    have ha : 0 < 2 * Real.pi * ((k : ℝ) + 1) := by positivity
    dsimp only [F]
    rw [integral_const_mul, integral_sin_mul_exp_neg_Ioi ha]
    ring
  rw [← h_lhs, htsum.symm, h_rhs, cot_series_exp_real ht]

/-! ### Part 3: Analytic Continuation of the Abel–Plana Formula -/

noncomputable def zPlus (M u : ℝ) : ℂ := (M : ℂ) + Complex.I * (u : ℂ)

lemma zPlus_neg (M u : ℝ) : zPlus M (-u) = (M : ℂ) - Complex.I * (u : ℂ) := by
  simp [zPlus, sub_eq_add_neg]

@[simp] lemma zPlus_re (M u : ℝ) : (zPlus M u).re = M := by
  simp [zPlus]

@[simp] lemma zPlus_im (M u : ℝ) : (zPlus M u).im = u := by
  simp [zPlus]

lemma zPlus_mem_slitPlane {M : ℝ} (hM : 0 < M) (u : ℝ) : zPlus M u ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hM]))

lemma zPlus_ne_zero {M : ℝ} (hM : 0 < M) (u : ℝ) : zPlus M u ≠ 0 :=
  Complex.slitPlane_ne_zero (zPlus_mem_slitPlane hM u)

lemma le_norm_zPlus {M : ℝ} (hM : 0 ≤ M) (u : ℝ) : M ≤ ‖zPlus M u‖ := by
  calc M = |(zPlus M u).re| := by rw [zPlus_re, abs_of_nonneg hM]
    _ ≤ ‖zPlus M u‖ := Complex.abs_re_le_norm _

lemma norm_zPlus_le {M : ℝ} (hM : 0 ≤ M) (u : ℝ) : ‖zPlus M u‖ ≤ M + |u| := by
  calc ‖zPlus M u‖ = ‖(M : ℂ) + Complex.I * (u : ℂ)‖ := rfl
    _ ≤ ‖(M : ℂ)‖ + ‖Complex.I * (u : ℂ)‖ := norm_add_le _ _
    _ = M + |u| := by
        rw [Complex.norm_real, Complex.norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM]

lemma abs_arg_zPlus_le {M : ℝ} (hM : 0 ≤ M) (u : ℝ) : |(zPlus M u).arg| ≤ Real.pi / 2 :=
  Complex.abs_arg_le_pi_div_two_iff.mpr (by simpa using hM)

lemma norm_zPlus_inv_le {M : ℝ} (hM : 1 ≤ M) (u : ℝ) : ‖(zPlus M u)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  have h1 : 1 ≤ ‖zPlus M u‖ := le_trans hM (le_norm_zPlus (by linarith) u)
  exact inv_le_one_of_one_le₀ h1

lemma norm_zPlus_cpow_neg_le_of_ball {M : ℝ} (hM : 1 ≤ M) {s s₀ : ℂ}
    (hs : s ∈ Metric.ball s₀ 1) (u : ℝ) :
    ‖(zPlus M u) ^ (-s)‖ ≤ (M + |u|) ^ (‖s₀‖ + 1) * Real.exp ((Real.pi / 2) * (‖s₀‖ + 1)) := by
  set K : ℝ := ‖s₀‖ + 1
  have hK : 0 ≤ K := by positivity
  have hs_norm : ‖s‖ ≤ K := by
    have hdist : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    calc ‖s‖ = ‖(s - s₀) + s₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖s₀‖ := by linarith
      _ = K := by ring
  have hsre : -s.re ≤ K := by
    calc -s.re ≤ |s.re| := neg_le_abs _
      _ ≤ ‖s‖ := Complex.abs_re_le_norm _
      _ ≤ K := hs_norm
  have hsim : |s.im| ≤ K := le_trans (Complex.abs_im_le_norm _) hs_norm
  have hz1 : 1 ≤ ‖zPlus M u‖ := le_trans hM (le_norm_zPlus (by linarith) u)
  have hz_pos : 0 < ‖zPlus M u‖ := lt_of_lt_of_le zero_lt_one hz1
  have hz_le : ‖zPlus M u‖ ≤ M + |u| := norm_zPlus_le (by linarith) u
  have hrpow1 : ‖zPlus M u‖ ^ (-s.re) ≤ ‖zPlus M u‖ ^ K :=
    Real.rpow_le_rpow_of_exponent_le hz1 hsre
  have hrpow2 : ‖zPlus M u‖ ^ K ≤ (M + |u|) ^ K :=
    Real.rpow_le_rpow hz_pos.le hz_le hK
  have hexp : Real.exp (-(zPlus M u).arg * (-s.im)) ≤ Real.exp ((Real.pi / 2) * K) := by
    apply Real.exp_le_exp.mpr
    calc -(zPlus M u).arg * (-s.im)
        = (zPlus M u).arg * s.im := by ring
      _ ≤ |(zPlus M u).arg * s.im| := le_abs_self _
      _ = |(zPlus M u).arg| * |s.im| := abs_mul _ _
      _ ≤ (Real.pi / 2) * K := mul_le_mul (abs_arg_zPlus_le (by linarith) u) hsim (abs_nonneg _)
          (by positivity)
  have hcpow : ‖(zPlus M u) ^ (-s)‖ ≤ ‖zPlus M u‖ ^ (-s.re) / Real.exp ((zPlus M u).arg * (-s.im)) := by
    simpa [neg_re, neg_im] using Complex.norm_cpow_le (zPlus M u) (-s)
  calc ‖(zPlus M u) ^ (-s)‖
      ≤ ‖zPlus M u‖ ^ (-s.re) / Real.exp ((zPlus M u).arg * (-s.im)) := hcpow
    _ = ‖zPlus M u‖ ^ (-s.re) * Real.exp (-(zPlus M u).arg * (-s.im)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
    _ ≤ (M + |u|) ^ K * Real.exp ((Real.pi / 2) * K) :=
        mul_le_mul (hrpow1.trans hrpow2) hexp (Real.exp_pos _).le (by positivity)

lemma norm_clog_zPlus_le {M : ℝ} (hM : 1 ≤ M) (u : ℝ) :
    ‖Complex.log (zPlus M u)‖ ≤ Real.log (M + |u|) + Real.pi / 2 := by
  have hz1 : 1 ≤ ‖zPlus M u‖ := le_trans hM (le_norm_zPlus (by linarith) u)
  have hz_pos : 0 < ‖zPlus M u‖ := lt_of_lt_of_le zero_lt_one hz1
  have hz_le : ‖zPlus M u‖ ≤ M + |u| := norm_zPlus_le (by linarith) u
  have hlog_eq : Complex.log (zPlus M u) =
      (Real.log ‖zPlus M u‖ : ℂ) + (zPlus M u).arg * Complex.I := by
    rw [← Complex.re_add_im (Complex.log (zPlus M u)), Complex.log_re, Complex.log_im]
  rw [hlog_eq]
  calc ‖(Real.log ‖zPlus M u‖ : ℂ) + (zPlus M u).arg * Complex.I‖
      ≤ ‖(Real.log ‖zPlus M u‖ : ℂ)‖ + ‖((zPlus M u).arg : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.log ‖zPlus M u‖| + |(zPlus M u).arg| := by
        rw [Complex.norm_real, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ = Real.log ‖zPlus M u‖ + |(zPlus M u).arg| := by
        rw [abs_of_nonneg (Real.log_nonneg hz1)]
    _ ≤ Real.log (M + |u|) + Real.pi / 2 :=
        add_le_add (Real.log_le_log hz_pos hz_le) (abs_arg_zPlus_le (by linarith) u)

lemma hasDerivAt_zPlus_cpow_neg_u {M : ℝ} (hM : 0 < M) (s : ℂ) (u : ℝ) :
    HasDerivAt (fun x : ℝ => (zPlus M x) ^ (-s))
      ((-s) * (zPlus M u) ^ (-s - 1) * Complex.I) u := by
  have hz : HasDerivAt (fun z : ℂ => (M : ℂ) + Complex.I * z) Complex.I (u : ℂ) := by
    simpa [mul_one] using ((hasDerivAt_id (u : ℂ)).const_mul Complex.I).const_add (M : ℂ)
  have hcp := hz.cpow_const (c := -s) (zPlus_mem_slitPlane hM u)
  exact hcp.comp_ofReal

lemma hasDerivAt_zPlus_cpow_neg_mul_clog_u {M : ℝ} (hM : 0 < M) (s : ℂ) (u : ℝ) :
    HasDerivAt (fun x : ℝ => (zPlus M x) ^ (-s) * Complex.log (zPlus M x))
      (((-s) * (zPlus M u) ^ (-s - 1) * Complex.I) * Complex.log (zPlus M u) +
        (zPlus M u) ^ (-s) * (Complex.I / zPlus M u)) u := by
  have hz : HasDerivAt (fun z : ℂ => (M : ℂ) + Complex.I * z) Complex.I (u : ℂ) := by
    simpa [mul_one] using ((hasDerivAt_id (u : ℂ)).const_mul Complex.I).const_add (M : ℂ)
  have hcp := hz.cpow_const (c := -s) (zPlus_mem_slitPlane hM u)
  have hlg := hz.clog (zPlus_mem_slitPlane hM u)
  exact (hcp.mul hlg).comp_ofReal

lemma pow_le_factorial_mul_exp {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    r ^ m ≤ (Nat.factorial m : ℝ) * Real.exp r := by
  have hsum := Real.sum_le_exp_of_nonneg hr (m + 1)
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hsingle : r ^ m / (Nat.factorial m : ℝ) ≤ Real.exp r :=
    le_trans (Finset.single_le_sum (f := fun i => r ^ i / (Nat.factorial i : ℝ))
      (fun _ _ => by positivity) hmem) hsum
  have hmpos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  calc r ^ m = (r ^ m / (Nat.factorial m : ℝ)) * (Nat.factorial m : ℝ) := by
        field_simp [hmpos.ne']
    _ ≤ Real.exp r * (Nat.factorial m : ℝ) := by gcongr
    _ = (Nat.factorial m : ℝ) * Real.exp r := by ring

lemma inv_exp_two_pi_sub_one_le {y : ℝ} (hy : 1 < y) :
    (Real.exp (2 * Real.pi * y) - 1)⁻¹ ≤ 2 * Real.exp (-(2 * Real.pi * y)) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1 : (2 : ℝ) ≤ 2 * Real.pi * y + 1 := by nlinarith
  have h_2le : (2 : ℝ) ≤ Real.exp (2 * Real.pi * y) :=
    le_trans h1 (Real.add_one_le_exp (2 * Real.pi * y))
  have h_sub_ge : (1 / 2 : ℝ) * Real.exp (2 * Real.pi * y) ≤ Real.exp (2 * Real.pi * y) - 1 := by
    linarith
  have hpos : 0 < (1 / 2 : ℝ) * Real.exp (2 * Real.pi * y) := by positivity
  rw [Real.exp_neg]
  calc (Real.exp (2 * Real.pi * y) - 1)⁻¹
      ≤ ((1 / 2 : ℝ) * Real.exp (2 * Real.pi * y))⁻¹ := inv_anti₀ hpos h_sub_ge
    _ = 2 * (Real.exp (2 * Real.pi * y))⁻¹ := by ring

lemma exp_mul_exp_neg_two_pi_le {y : ℝ} (hy : 0 ≤ y) :
    Real.exp y * Real.exp (-(2 * Real.pi * y)) ≤ Real.exp (-y) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

noncomputable def apIntegrand (M : ℝ) (s : ℂ) (y : ℝ) : ℂ :=
  ((zPlus M (-y) ^ (-s) - zPlus M y ^ (-s)) / (2 * Complex.I)) *
    ((Real.exp (2 * Real.pi * y) - 1)⁻¹ : ℝ)

noncomputable def apIntegrandDeriv (M : ℝ) (s : ℂ) (y : ℝ) : ℂ :=
  ((zPlus M y ^ (-s) * Complex.log (zPlus M y) -
      zPlus M (-y) ^ (-s) * Complex.log (zPlus M (-y))) / (2 * Complex.I)) *
    ((Real.exp (2 * Real.pi * y) - 1)⁻¹ : ℝ)

noncomputable def apRHS (N : ℕ) (s : ℂ) : ℂ :=
  let M : ℝ := (N : ℝ) + 1
  (((M : ℂ) ^ (1 - s)) / (s - 1)) + (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) +
    ((M : ℂ) ^ (-s) / 2) +
    2 * ∫ y in Ioi (0 : ℝ), apIntegrand M s y

lemma norm_apIntegrand_le_of_ball {M : ℝ} (hM : 1 ≤ M) (s₀ : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Metric.ball s₀ 1, ∀ y ∈ Ioi (0 : ℝ),
      ‖apIntegrand M s y‖ ≤ C * Real.exp (-y) := by
  set K : ℝ := ‖s₀‖ + 1
  set E₀ : ℝ := Real.exp ((Real.pi / 2) * K)
  set C₁ : ℝ := K * ((M + 1) ^ K * E₀) / (2 * Real.pi)
  set m : ℕ := Nat.ceil K
  set C₂ : ℝ := 2 * (Nat.factorial m : ℝ) * Real.exp M * E₀
  refine ⟨max (C₁ * Real.exp 1) C₂, by positivity, ?_⟩
  intro s hs y hy
  rw [mem_Ioi] at hy
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hs_norm : ‖s‖ ≤ K := by
    have hdist : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    calc ‖s‖ = ‖(s - s₀) + s₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖s₀‖ := by linarith
      _ = K := by ring
  have h2piy : 0 < 2 * Real.pi * y := by positivity
  have hexp_sub_pos : 0 < Real.exp (2 * Real.pi * y) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr h2piy)
  have h_inv_norm : ‖(((Real.exp (2 * Real.pi * y) - 1)⁻¹ : ℝ) : ℂ)‖ =
      (Real.exp (2 * Real.pi * y) - 1)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hexp_sub_pos.le)]
  have h_two_i : ‖(2 : ℂ) * Complex.I‖ = 2 := by
    rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  rcases le_or_gt y 1 with hy1 | hy1
  · have h_mvt : ‖zPlus M (-y) ^ (-s) - zPlus M y ^ (-s)‖ ≤
        (K * ((M + 1) ^ K * E₀)) * (2 * y) := by
      have hf : ∀ u ∈ Icc (-1 : ℝ) 1,
          HasDerivWithinAt (fun x : ℝ => zPlus M x ^ (-s))
            ((-s) * zPlus M u ^ (-s - 1) * Complex.I) (Icc (-1 : ℝ) 1) u :=
        fun u _ => (hasDerivAt_zPlus_cpow_neg_u hMpos s u).hasDerivWithinAt
      have hbd : ∀ u ∈ Icc (-1 : ℝ) 1,
          ‖(-s) * zPlus M u ^ (-s - 1) * Complex.I‖ ≤ K * ((M + 1) ^ K * E₀) := by
        intro u hu
        have habsu : |u| ≤ 1 := abs_le.mpr hu
        have hsub : zPlus M u ^ (-s - 1) = zPlus M u ^ (-s) * (zPlus M u)⁻¹ := by
          rw [sub_eq_add_neg, Complex.cpow_add _ _ (zPlus_ne_zero hMpos u), Complex.cpow_neg_one]
        have hz_bd : ‖zPlus M u ^ (-s)‖ ≤ (M + 1) ^ K * E₀ := by
          refine le_trans (norm_zPlus_cpow_neg_le_of_ball hM hs u) ?_
          gcongr
        calc ‖(-s) * zPlus M u ^ (-s - 1) * Complex.I‖
            = ‖s‖ * ‖zPlus M u ^ (-s - 1)‖ * 1 := by
              rw [Complex.norm_mul, Complex.norm_mul, norm_neg, Complex.norm_I]
          _ = ‖s‖ * (‖zPlus M u ^ (-s)‖ * ‖(zPlus M u)⁻¹‖) := by
              rw [mul_one, hsub, Complex.norm_mul]
          _ ≤ K * (((M + 1) ^ K * E₀) * 1) := by
              gcongr; exact norm_zPlus_inv_le hM u
          _ = K * ((M + 1) ^ K * E₀) := by ring
      have hmv := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hf hbd
        (show y ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, hy1⟩)
        (show -y ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      have hnorm_dist : ‖-y - y‖ = 2 * y := by
        rw [Real.norm_eq_abs, show -y - y = -(2 * y) by ring, abs_neg, abs_of_pos (by linarith)]
      simpa [hnorm_dist] using hmv
    have hexp_ge : 2 * Real.pi * y ≤ Real.exp (2 * Real.pi * y) - 1 := by
      linarith [Real.add_one_le_exp (2 * Real.pi * y)]
    have hinv_le : (Real.exp (2 * Real.pi * y) - 1)⁻¹ ≤ (2 * Real.pi * y)⁻¹ :=
      inv_anti₀ h2piy hexp_ge
    have h_ap_bd : ‖apIntegrand M s y‖ ≤ C₁ := by
      dsimp only [apIntegrand]
      rw [Complex.norm_mul, Complex.norm_div, h_two_i, h_inv_norm]
      calc (‖zPlus M (-y) ^ (-s) - zPlus M y ^ (-s)‖ / 2) * (Real.exp (2 * Real.pi * y) - 1)⁻¹
          ≤ ((K * ((M + 1) ^ K * E₀) * (2 * y)) / 2) * (2 * Real.pi * y)⁻¹ := by
            gcongr
        _ = C₁ := by
            have hyne : y ≠ 0 := hy.ne'
            have hpne : Real.pi ≠ 0 := Real.pi_ne_zero
            dsimp only [C₁]
            field_simp [hyne, hpne]
    have h_exp1 : 1 ≤ Real.exp 1 * Real.exp (-y) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc ‖apIntegrand M s y‖ ≤ C₁ := h_ap_bd
      _ = C₁ * 1 := (mul_one _).symm
      _ ≤ C₁ * (Real.exp 1 * Real.exp (-y)) := by gcongr
      _ = (C₁ * Real.exp 1) * Real.exp (-y) := by ring
      _ ≤ max (C₁ * Real.exp 1) C₂ * Real.exp (-y) := by gcongr; exact le_max_left _ _
  · have hK_le : K ≤ (m : ℝ) := Nat.le_ceil K
    have hm_bound : ∀ u : ℝ, |u| = y →
        ‖zPlus M u ^ (-s)‖ ≤ (Nat.factorial m : ℝ) * Real.exp M * Real.exp y * E₀ := by
      intro u hu
      have hMy : 1 ≤ M + y := by linarith
      have h_pow : (M + |u|) ^ K ≤ (M + y) ^ (m : ℝ) := by
        rw [hu]
        exact Real.rpow_le_rpow_of_exponent_le hMy hK_le
      have h_fac2 : (M + y) ^ (m : ℝ) ≤ (Nat.factorial m : ℝ) * Real.exp M * Real.exp y := by
        rw [Real.rpow_natCast]
        have := pow_le_factorial_mul_exp (show 0 ≤ M + y by linarith) m
        rw [Real.exp_add] at this
        linarith
      calc ‖zPlus M u ^ (-s)‖
          ≤ (M + |u|) ^ K * E₀ := norm_zPlus_cpow_neg_le_of_ball hM hs u
        _ ≤ ((Nat.factorial m : ℝ) * Real.exp M * Real.exp y) * E₀ :=
            mul_le_mul_of_nonneg_right (h_pow.trans h_fac2) (by positivity)
        _ = (Nat.factorial m : ℝ) * Real.exp M * Real.exp y * E₀ := by ring
    have h_tri : ‖zPlus M (-y) ^ (-s) - zPlus M y ^ (-s)‖ ≤
        2 * ((Nat.factorial m : ℝ) * Real.exp M * E₀) * Real.exp y := by
      have h1 := hm_bound (-y) (by rw [abs_neg, abs_of_pos hy])
      have h2 := hm_bound y (abs_of_pos hy)
      calc ‖zPlus M (-y) ^ (-s) - zPlus M y ^ (-s)‖
          ≤ ‖zPlus M (-y) ^ (-s)‖ + ‖zPlus M y ^ (-s)‖ := norm_sub_le _ _
        _ ≤ ((Nat.factorial m : ℝ) * Real.exp M * Real.exp y * E₀) +
            ((Nat.factorial m : ℝ) * Real.exp M * Real.exp y * E₀) := add_le_add h1 h2
        _ = 2 * ((Nat.factorial m : ℝ) * Real.exp M * E₀) * Real.exp y := by ring
    have h_inv_bd := inv_exp_two_pi_sub_one_le hy1
    have h_y_bd := exp_mul_exp_neg_two_pi_le hy.le
    calc ‖apIntegrand M s y‖
        = (‖zPlus M (-y) ^ (-s) - zPlus M y ^ (-s)‖ / 2) * (Real.exp (2 * Real.pi * y) - 1)⁻¹ := by
          dsimp only [apIntegrand]
          rw [Complex.norm_mul, Complex.norm_div, h_two_i, h_inv_norm]
      _ ≤ (2 * ((Nat.factorial m : ℝ) * Real.exp M * E₀) * Real.exp y / 2) *
          (2 * Real.exp (-(2 * Real.pi * y))) := by gcongr
      _ = C₂ * (Real.exp y * Real.exp (-(2 * Real.pi * y))) := by dsimp only [C₂]; ring
      _ ≤ C₂ * Real.exp (-y) := by gcongr
      _ ≤ max (C₁ * Real.exp 1) C₂ * Real.exp (-y) := by gcongr; exact le_max_right _ _

lemma norm_apIntegrandDeriv_le_of_ball {M : ℝ} (hM : 1 ≤ M) (s₀ : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Metric.ball s₀ 1, ∀ y ∈ Ioi (0 : ℝ),
      ‖apIntegrandDeriv M s y‖ ≤ C * Real.exp (-y) := by
  set K : ℝ := ‖s₀‖ + 1
  set E₀ : ℝ := Real.exp ((Real.pi / 2) * K)
  set D_mv : ℝ := (K * (Real.log (M + 1) + Real.pi / 2) + 1) * ((M + 1) ^ K * E₀)
  set C₁ : ℝ := D_mv / (2 * Real.pi)
  set m : ℕ := Nat.ceil K
  set C₂ : ℝ := 6 * (Nat.factorial (m + 1) : ℝ) * Real.exp M * E₀
  refine ⟨max (C₁ * Real.exp 1) C₂, by positivity, ?_⟩
  intro s hs y hy
  rw [mem_Ioi] at hy
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hs_norm : ‖s‖ ≤ K := by
    have hdist : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    calc ‖s‖ = ‖(s - s₀) + s₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖s₀‖ := by linarith
      _ = K := by ring
  have h2piy : 0 < 2 * Real.pi * y := by positivity
  have hexp_sub_pos : 0 < Real.exp (2 * Real.pi * y) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr h2piy)
  have h_inv_norm : ‖(((Real.exp (2 * Real.pi * y) - 1)⁻¹ : ℝ) : ℂ)‖ =
      (Real.exp (2 * Real.pi * y) - 1)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hexp_sub_pos.le)]
  have h_two_i : ‖(2 : ℂ) * Complex.I‖ = 2 := by
    rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  rcases le_or_gt y 1 with hy1 | hy1
  · have h_mvt : ‖zPlus M y ^ (-s) * Complex.log (zPlus M y) -
        zPlus M (-y) ^ (-s) * Complex.log (zPlus M (-y))‖ ≤ D_mv * (2 * y) := by
      have hf : ∀ u ∈ Icc (-1 : ℝ) 1,
          HasDerivWithinAt (fun x : ℝ => zPlus M x ^ (-s) * Complex.log (zPlus M x))
            (((-s) * zPlus M u ^ (-s - 1) * Complex.I) * Complex.log (zPlus M u) +
              zPlus M u ^ (-s) * (Complex.I / zPlus M u)) (Icc (-1 : ℝ) 1) u :=
        fun u _ => (hasDerivAt_zPlus_cpow_neg_mul_clog_u hMpos s u).hasDerivWithinAt
      have hbd : ∀ u ∈ Icc (-1 : ℝ) 1,
          ‖((-s) * zPlus M u ^ (-s - 1) * Complex.I) * Complex.log (zPlus M u) +
              zPlus M u ^ (-s) * (Complex.I / zPlus M u)‖ ≤ D_mv := by
        intro u hu
        have habsu : |u| ≤ 1 := abs_le.mpr hu
        have hsub : zPlus M u ^ (-s - 1) = zPlus M u ^ (-s) * (zPlus M u)⁻¹ := by
          rw [sub_eq_add_neg, Complex.cpow_add _ _ (zPlus_ne_zero hMpos u), Complex.cpow_neg_one]
        have hz_bd : ‖zPlus M u ^ (-s)‖ ≤ (M + 1) ^ K * E₀ := by
          refine le_trans (norm_zPlus_cpow_neg_le_of_ball hM hs u) ?_; gcongr
        have hlog_bd : ‖Complex.log (zPlus M u)‖ ≤ Real.log (M + 1) + Real.pi / 2 := by
          have hm1 : 0 < M + |u| := by linarith [abs_nonneg u]
          have hlg := Real.log_le_log hm1 (by linarith : M + |u| ≤ M + 1)
          linarith [norm_clog_zPlus_le hM u]
        have hinv1 : ‖(zPlus M u)⁻¹‖ ≤ 1 := norm_zPlus_inv_le hM u
        have h_div_bd : ‖Complex.I / zPlus M u‖ ≤ 1 := by
          rw [div_eq_mul_inv, Complex.norm_mul, Complex.norm_I, one_mul]; exact hinv1
        have h_term1 : ‖((-s) * zPlus M u ^ (-s - 1) * Complex.I) * Complex.log (zPlus M u)‖ ≤
            (K * ((M + 1) ^ K * E₀)) * (Real.log (M + 1) + Real.pi / 2) := by
          rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_mul, norm_neg, Complex.norm_I,
            mul_one, hsub, Complex.norm_mul]
          have hlg0 : 0 ≤ Real.log (M + 1) + Real.pi / 2 :=
            add_nonneg (Real.log_nonneg (by linarith)) (by positivity)
          calc ‖s‖ * (‖zPlus M u ^ (-s)‖ * ‖(zPlus M u)⁻¹‖) * ‖Complex.log (zPlus M u)‖
              ≤ K * (((M + 1) ^ K * E₀) * 1) * (Real.log (M + 1) + Real.pi / 2) := by gcongr
            _ = (K * ((M + 1) ^ K * E₀)) * (Real.log (M + 1) + Real.pi / 2) := by ring
        have h_term2 : ‖zPlus M u ^ (-s) * (Complex.I / zPlus M u)‖ ≤ (M + 1) ^ K * E₀ := by
          rw [Complex.norm_mul]
          calc ‖zPlus M u ^ (-s)‖ * ‖Complex.I / zPlus M u‖
              ≤ ((M + 1) ^ K * E₀) * 1 := by gcongr
            _ = (M + 1) ^ K * E₀ := mul_one _
        calc ‖((-s) * zPlus M u ^ (-s - 1) * Complex.I) * Complex.log (zPlus M u) +
                zPlus M u ^ (-s) * (Complex.I / zPlus M u)‖
            ≤ ‖((-s) * zPlus M u ^ (-s - 1) * Complex.I) * Complex.log (zPlus M u)‖ +
                ‖zPlus M u ^ (-s) * (Complex.I / zPlus M u)‖ := norm_add_le _ _
          _ ≤ (K * ((M + 1) ^ K * E₀)) * (Real.log (M + 1) + Real.pi / 2) +
                ((M + 1) ^ K * E₀) := add_le_add h_term1 h_term2
          _ = D_mv := by dsimp only [D_mv]; ring
      have hmv := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hf hbd
        (show -y ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)
        (show y ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, hy1⟩)
      have hnorm_dist : ‖y - (-y)‖ = 2 * y := by
        rw [Real.norm_eq_abs, show y - (-y) = 2 * y by ring, abs_of_pos (by linarith)]
      rw [hnorm_dist] at hmv
      exact hmv
    have hexp_ge : 2 * Real.pi * y ≤ Real.exp (2 * Real.pi * y) - 1 := by
      linarith [Real.add_one_le_exp (2 * Real.pi * y)]
    have hinv_le : (Real.exp (2 * Real.pi * y) - 1)⁻¹ ≤ (2 * Real.pi * y)⁻¹ :=
      inv_anti₀ h2piy hexp_ge
    have hD_mv : 0 ≤ D_mv :=
      mul_nonneg (add_nonneg (mul_nonneg (by positivity)
        (add_nonneg (Real.log_nonneg (by linarith)) (by positivity))) zero_le_one) (by positivity)
    have h_ap_bd : ‖apIntegrandDeriv M s y‖ ≤ C₁ := by
      dsimp only [apIntegrandDeriv]
      rw [Complex.norm_mul, Complex.norm_div, h_two_i, h_inv_norm]
      calc (‖zPlus M y ^ (-s) * Complex.log (zPlus M y) -
              zPlus M (-y) ^ (-s) * Complex.log (zPlus M (-y))‖ / 2) *
              (Real.exp (2 * Real.pi * y) - 1)⁻¹
          ≤ ((D_mv * (2 * y)) / 2) * (2 * Real.pi * y)⁻¹ := by gcongr
        _ = C₁ := by
            have hyne : y ≠ 0 := hy.ne'
            have hpne : Real.pi ≠ 0 := Real.pi_ne_zero
            dsimp only [C₁]; field_simp [hyne, hpne]
    have hC₁ : 0 ≤ C₁ := div_nonneg hD_mv (by positivity)
    have h_exp1 : 1 ≤ Real.exp 1 * Real.exp (-y) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖apIntegrandDeriv M s y‖ ≤ C₁ := h_ap_bd
      _ = C₁ * 1 := (mul_one _).symm
      _ ≤ C₁ * (Real.exp 1 * Real.exp (-y)) := by gcongr
      _ = (C₁ * Real.exp 1) * Real.exp (-y) := by ring
      _ ≤ max (C₁ * Real.exp 1) C₂ * Real.exp (-y) := by gcongr; exact le_max_left _ _
  · have hK_le : K ≤ (m : ℝ) := Nat.le_ceil K
    have hm_bound : ∀ u : ℝ, |u| = y →
        ‖zPlus M u ^ (-s) * Complex.log (zPlus M u)‖ ≤
          3 * (Nat.factorial (m + 1) : ℝ) * Real.exp M * Real.exp y * E₀ := by
      intro u hu
      have hMy1 : 1 ≤ M + y := by linarith
      have h_pow : (M + |u|) ^ K ≤ (M + y) ^ (m : ℝ) := by
        rw [hu]; exact Real.rpow_le_rpow_of_exponent_le hMy1 hK_le
      have h_log : Real.log (M + |u|) + Real.pi / 2 ≤ 3 * (M + y) := by
        have hpi4 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_d4]
        have hlog1 : Real.log (M + |u|) ≤ M + y := by
          rw [hu]; exact le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
        linarith
      have h_fac2 : (M + y) ^ (m + 1 : ℕ) ≤
          (Nat.factorial (m + 1) : ℝ) * Real.exp M * Real.exp y := by
        have := pow_le_factorial_mul_exp (show 0 ≤ M + y by linarith) (m + 1)
        rw [Real.exp_add] at this; linarith
      rw [Complex.norm_mul]
      calc ‖zPlus M u ^ (-s)‖ * ‖Complex.log (zPlus M u)‖
          ≤ ((M + |u|) ^ K * E₀) * (Real.log (M + |u|) + Real.pi / 2) := by
            gcongr
            · exact norm_zPlus_cpow_neg_le_of_ball hM hs u
            · exact norm_clog_zPlus_le hM u
        _ ≤ ((M + y) ^ (m : ℝ) * E₀) * (3 * (M + y)) := by
            gcongr
            rw [hu]
            exact add_nonneg (Real.log_nonneg hMy1) (by positivity)
        _ = 3 * ((M + y) ^ (m + 1 : ℕ)) * E₀ := by
            rw [Real.rpow_natCast, pow_succ]; ring
        _ ≤ 3 * ((Nat.factorial (m + 1) : ℝ) * Real.exp M * Real.exp y) * E₀ := by gcongr
        _ = 3 * (Nat.factorial (m + 1) : ℝ) * Real.exp M * Real.exp y * E₀ := by ring
    have h_tri : ‖zPlus M y ^ (-s) * Complex.log (zPlus M y) -
        zPlus M (-y) ^ (-s) * Complex.log (zPlus M (-y))‖ ≤
        6 * ((Nat.factorial (m + 1) : ℝ) * Real.exp M * E₀) * Real.exp y := by
      have h1 := hm_bound y (abs_of_pos hy)
      have h2 := hm_bound (-y) (by rw [abs_neg, abs_of_pos hy])
      calc ‖zPlus M y ^ (-s) * Complex.log (zPlus M y) -
              zPlus M (-y) ^ (-s) * Complex.log (zPlus M (-y))‖
          ≤ ‖zPlus M y ^ (-s) * Complex.log (zPlus M y)‖ +
              ‖zPlus M (-y) ^ (-s) * Complex.log (zPlus M (-y))‖ := norm_sub_le _ _
        _ ≤ 3 * (Nat.factorial (m + 1) : ℝ) * Real.exp M * Real.exp y * E₀ +
              3 * (Nat.factorial (m + 1) : ℝ) * Real.exp M * Real.exp y * E₀ := add_le_add h1 h2
        _ = 6 * ((Nat.factorial (m + 1) : ℝ) * Real.exp M * E₀) * Real.exp y := by ring
    have h_inv_bd := inv_exp_two_pi_sub_one_le hy1
    have h_y_bd := exp_mul_exp_neg_two_pi_le hy.le
    calc ‖apIntegrandDeriv M s y‖
        = (‖zPlus M y ^ (-s) * Complex.log (zPlus M y) -
              zPlus M (-y) ^ (-s) * Complex.log (zPlus M (-y))‖ / 2) *
              (Real.exp (2 * Real.pi * y) - 1)⁻¹ := by
          dsimp only [apIntegrandDeriv]
          rw [Complex.norm_mul, Complex.norm_div, h_two_i, h_inv_norm]
      _ ≤ (6 * ((Nat.factorial (m + 1) : ℝ) * Real.exp M * E₀) * Real.exp y / 2) *
            (2 * Real.exp (-(2 * Real.pi * y))) := by gcongr
      _ = C₂ * (Real.exp y * Real.exp (-(2 * Real.pi * y))) := by dsimp only [C₂]; ring
      _ ≤ C₂ * Real.exp (-y) := by gcongr
      _ ≤ max (C₁ * Real.exp 1) C₂ * Real.exp (-y) := by gcongr; exact le_max_right _ _

lemma continuousOn_zPlus_real (M : ℝ) : Continuous (fun y : ℝ => zPlus M y) := by
  unfold zPlus; fun_prop

lemma aestronglyMeasurable_apIntegrand {M : ℝ} (hM : 0 < M) (s : ℂ) :
    AEStronglyMeasurable (apIntegrand M s) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro y hy
  rw [mem_Ioi] at hy
  have hz_neg : Continuous (fun x : ℝ => zPlus M (-x)) :=
    (continuousOn_zPlus_real M).comp continuous_neg
  have hz1 : ContinuousAt (fun x : ℝ => zPlus M (-x) ^ (-s)) y :=
    hz_neg.continuousAt.cpow continuousAt_const (zPlus_mem_slitPlane hM (-y))
  have hz2 : ContinuousAt (fun x : ℝ => zPlus M x ^ (-s)) y :=
    (continuousOn_zPlus_real M).continuousAt.cpow continuousAt_const (zPlus_mem_slitPlane hM y)
  have hden : ContinuousAt (fun x : ℝ => ((Real.exp (2 * Real.pi * x) - 1)⁻¹ : ℝ)) y := by
    refine ContinuousAt.inv₀ (by fun_prop) ?_
    exact ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  exact (((hz1.sub hz2).div_const (2 * Complex.I)).mul
    (Complex.continuous_ofReal.continuousAt.comp hden)).continuousWithinAt

lemma aestronglyMeasurable_apIntegrandDeriv {M : ℝ} (hM : 0 < M) (s : ℂ) :
    AEStronglyMeasurable (apIntegrandDeriv M s) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro y hy
  rw [mem_Ioi] at hy
  have hz_pos : ContinuousAt (fun x : ℝ => zPlus M x) y := (continuousOn_zPlus_real M).continuousAt
  have hz_neg_c : Continuous (fun x : ℝ => zPlus M (-x)) :=
    (continuousOn_zPlus_real M).comp continuous_neg
  have hz_neg : ContinuousAt (fun x : ℝ => zPlus M (-x)) y := hz_neg_c.continuousAt
  have h1 : ContinuousAt (fun x : ℝ => zPlus M x ^ (-s) * Complex.log (zPlus M x)) y :=
    (hz_pos.cpow continuousAt_const (zPlus_mem_slitPlane hM y)).mul
      (hz_pos.clog (zPlus_mem_slitPlane hM y))
  have h2 : ContinuousAt (fun x : ℝ => zPlus M (-x) ^ (-s) * Complex.log (zPlus M (-x))) y :=
    (hz_neg.cpow continuousAt_const (zPlus_mem_slitPlane hM (-y))).mul
      (hz_neg.clog (zPlus_mem_slitPlane hM (-y)))
  have hden : ContinuousAt (fun x : ℝ => ((Real.exp (2 * Real.pi * x) - 1)⁻¹ : ℝ)) y := by
    refine ContinuousAt.inv₀ (by fun_prop) ?_
    exact ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  exact (((h1.sub h2).div_const (2 * Complex.I)).mul
    (Complex.continuous_ofReal.continuousAt.comp hden)).continuousWithinAt

lemma integrableOn_apIntegrand {M : ℝ} (hM : 1 ≤ M) (s : ℂ) :
    IntegrableOn (apIntegrand M s) (Ioi 0) := by
  obtain ⟨C, _, hC⟩ := norm_apIntegrand_le_of_ball hM s
  have hbound : IntegrableOn (fun y : ℝ => C * Real.exp (-y)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul C
  refine Integrable.mono' hbound (aestronglyMeasurable_apIntegrand (by linarith) s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact hC s (Metric.mem_ball_self zero_lt_one) y hy

lemma hasDerivAt_apIntegral {M : ℝ} (hM : 1 ≤ M) (s₀ : ℂ) :
    HasDerivAt (fun s : ℂ => ∫ y in Ioi (0 : ℝ), apIntegrand M s y)
      (∫ y in Ioi (0 : ℝ), apIntegrandDeriv M s₀ y) s₀ := by
  have hMpos : 0 < M := by linarith
  obtain ⟨C, _, hC⟩ := norm_apIntegrandDeriv_le_of_ball hM s₀
  have h_meas : ∀ᶠ s in 𝓝 s₀,
      AEStronglyMeasurable (apIntegrand M s) (volume.restrict (Ioi 0)) :=
    Filter.Eventually.of_forall fun s => aestronglyMeasurable_apIntegrand hMpos s
  have h_int : Integrable (apIntegrand M s₀) (volume.restrict (Ioi 0)) :=
    integrableOn_apIntegrand hM s₀
  have h_meas' : AEStronglyMeasurable (apIntegrandDeriv M s₀) (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_apIntegrandDeriv hMpos s₀
  have h_bound : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ s ∈ Metric.ball s₀ 1, ‖apIntegrandDeriv M s y‖ ≤ C * Real.exp (-y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy s hs
    exact hC s hs y hy
  have h_bound_int : Integrable (fun y : ℝ => C * Real.exp (-y)) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_neg_Ioi 0).const_mul C
  have h_diff : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ s ∈ Metric.ball s₀ 1,
        HasDerivAt (fun s : ℂ => apIntegrand M s y) (apIntegrandDeriv M s y) s := by
    refine Filter.Eventually.of_forall fun y s _ => ?_
    have hd1 : HasDerivAt (fun w : ℂ => zPlus M (-y) ^ (-w))
        (zPlus M (-y) ^ (-s) * Complex.log (zPlus M (-y)) * (-1)) s := by
      have hneg : HasDerivAt (fun w : ℂ => -w) (-1) s := (hasDerivAt_id s).neg
      exact hneg.const_cpow (Or.inl (zPlus_ne_zero hMpos (-y)))
    have hd2 : HasDerivAt (fun w : ℂ => zPlus M y ^ (-w))
        (zPlus M y ^ (-s) * Complex.log (zPlus M y) * (-1)) s := by
      have hneg : HasDerivAt (fun w : ℂ => -w) (-1) s := (hasDerivAt_id s).neg
      exact hneg.const_cpow (Or.inl (zPlus_ne_zero hMpos y))
    have hd := ((hd1.sub hd2).div_const (2 * Complex.I)).mul_const
      (((Real.exp (2 * Real.pi * y) - 1)⁻¹ : ℝ) : ℂ)
    refine hd.congr_deriv ?_
    dsimp only [apIntegrandDeriv]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ zero_lt_one)
    h_meas h_int h_meas' h_bound h_bound_int h_diff).2

lemma analyticOnNhd_apRHS (N : ℕ) : AnalyticOnNhd ℂ (apRHS N) {1}ᶜ := by
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) isOpen_compl_singleton
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hM1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hMne : (((N : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : (N : ℝ) + 1 ≠ 0)
  have hd1 : DifferentiableAt ℂ (fun w : ℂ => (((N : ℝ) + 1 : ℝ) : ℂ) ^ (1 - w) / (w - 1)) s :=
    ((((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)).const_cpow
      (Or.inl hMne)).differentiableAt).div ((differentiableAt_id).sub_const 1) hs1
  have hd2 : DifferentiableAt ℂ (fun w : ℂ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) s := by
    refine DifferentiableAt.fun_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (((hasDerivAt_id s).neg).const_cpow (Or.inl hnne)).differentiableAt
  have hd3 : DifferentiableAt ℂ (fun w : ℂ => (((N : ℝ) + 1 : ℝ) : ℂ) ^ (-w) / 2) s :=
    ((((hasDerivAt_id s).neg).const_cpow (Or.inl hMne)).differentiableAt).div_const 2
  have hd4 : DifferentiableAt ℂ
      (fun w : ℂ => 2 * ∫ y in Ioi (0 : ℝ), apIntegrand ((N : ℝ) + 1) w y) s :=
    ((hasDerivAt_apIntegral hM1 s).differentiableAt).const_mul 2
  exact (((hd1.add hd2).add hd3).add hd4).differentiableWithinAt

lemma abel_plana_eq_of_two_lt_re {N : ℕ} {s : ℂ} (hs : 2 < s.re) :
    riemannZeta s = apRHS N s := by
  set M : ℝ := (N : ℝ) + 1
  have hM1 : 1 ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hMpos : 0 < M := by linarith
  have hs0 : 0 < s.re := by linarith
  have hs1 : 1 < s.re := by linarith
  have hsm1_re : 0 < (s - 1).re := by rw [sub_re, one_re]; linarith
  have hsm1_ne : s - 1 ≠ 0 := by
    intro h; apply_fun Complex.re at h; rw [sub_re, one_re, zero_re] at h; linarith
  let K : ℝ → ℝ → ℂ := fun t y =>
    (t : ℂ) ^ (s - 1) * Complex.exp (-(M : ℂ) * (t : ℂ)) *
      ((Real.sin (y * t) / (Real.exp (2 * Real.pi * y) - 1) : ℝ) : ℂ)
  have hf_int : IntegrableOn (fun t : ℝ => t ^ s.re * Real.exp (-M * t)) (Ioi 0) := by
    simpa [add_sub_cancel_right] using
      integrableOn_real_rpow_mul_exp_neg (σ := s.re + 1) (r := M) (by linarith) hMpos
  have hg_int : IntegrableOn (fun y : ℝ => y / (Real.exp (2 * Real.pi * y) - 1)) (Ioi 0) := by
    set Cg : ℝ := max (Real.exp 1 / (2 * Real.pi)) 2
    have hbound : IntegrableOn (fun y : ℝ => Cg * Real.exp (-y)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul Cg
    have hmeas : AEStronglyMeasurable
        (fun y : ℝ => y / (Real.exp (2 * Real.pi * y) - 1)) (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro y hy
      rw [mem_Ioi] at hy
      have hnum : ContinuousAt (fun x : ℝ => x) y := continuous_id.continuousAt
      have hden : ContinuousAt (fun x : ℝ => Real.exp (2 * Real.pi * x) - 1) y := by
        fun_prop
      exact (hnum.div hden (ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))))).continuousWithinAt
    refine Integrable.mono' hbound hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [mem_Ioi] at hy
    have h2piy : 0 < 2 * Real.pi * y := by positivity
    have hsubpos : 0 < Real.exp (2 * Real.pi * y) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr h2piy)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hy.le hsubpos.le)]
    rcases le_or_gt y 1 with hy1 | hy1
    · have hexp_ge : 2 * Real.pi * y ≤ Real.exp (2 * Real.pi * y) - 1 := by
        linarith [Real.add_one_le_exp (2 * Real.pi * y)]
      have hdiv_le : y / (Real.exp (2 * Real.pi * y) - 1) ≤ 1 / (2 * Real.pi) := by
        calc y / (Real.exp (2 * Real.pi * y) - 1)
            ≤ y / (2 * Real.pi * y) := by gcongr
          _ = 1 / (2 * Real.pi) := by
              have hyne : y ≠ 0 := hy.ne'
              have hpne : Real.pi ≠ 0 := Real.pi_ne_zero
              field_simp [hyne, hpne]
      have hexp1 : 1 ≤ Real.exp 1 * Real.exp (-y) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      calc y / (Real.exp (2 * Real.pi * y) - 1)
          ≤ 1 / (2 * Real.pi) := hdiv_le
        _ = (1 / (2 * Real.pi)) * 1 := (mul_one _).symm
        _ ≤ (1 / (2 * Real.pi)) * (Real.exp 1 * Real.exp (-y)) := by gcongr
        _ = (Real.exp 1 / (2 * Real.pi)) * Real.exp (-y) := by ring
        _ ≤ Cg * Real.exp (-y) := by gcongr; exact le_max_left _ _
    · have hinv := inv_exp_two_pi_sub_one_le hy1
      have hy_exp : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
      have hybd := exp_mul_exp_neg_two_pi_le hy.le
      calc y / (Real.exp (2 * Real.pi * y) - 1)
          = y * (Real.exp (2 * Real.pi * y) - 1)⁻¹ := div_eq_mul_inv _ _
        _ ≤ Real.exp y * (2 * Real.exp (-(2 * Real.pi * y))) := by gcongr
        _ = 2 * (Real.exp y * Real.exp (-(2 * Real.pi * y))) := by ring
        _ ≤ 2 * Real.exp (-y) := by gcongr
        _ ≤ Cg * Real.exp (-y) := by gcongr; exact le_max_right _ _
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hK_meas : AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
      intro p hp
      rcases hp with ⟨ht, hy⟩
      rw [mem_Ioi] at ht hy
      have h1 : ContinuousAt (fun q : ℝ × ℝ => (q.1 : ℂ) ^ (s - 1)) p :=
        (Complex.continuous_ofReal.continuousAt.comp continuous_fst.continuousAt).cpow
          continuousAt_const (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [ht])))
      have h2 : ContinuousAt (fun q : ℝ × ℝ => Complex.exp (-(M : ℂ) * (q.1 : ℂ))) p := by
        fun_prop
      have h3 : ContinuousAt (fun q : ℝ × ℝ =>
          ((Real.sin (q.2 * q.1) / (Real.exp (2 * Real.pi * q.2) - 1) : ℝ) : ℂ)) p :=
        Complex.continuous_ofReal.continuousAt.comp <|
          ContinuousAt.div (by fun_prop) (by fun_prop)
            (ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))))
      exact ((h1.mul h2).mul h3).continuousWithinAt
    refine Integrable.mono' (hf_int.mul_prod hg_int) hK_meas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    rcases hp with ⟨ht, hy⟩
    rw [mem_Ioi] at ht hy
    have hsubpos : 0 < Real.exp (2 * Real.pi * p.2) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    have h_f_norm : ‖(p.1 : ℂ) ^ (s - 1) * Complex.exp (-(M : ℂ) * (p.1 : ℂ))‖ =
        p.1 ^ (s.re - 1) * Real.exp (-M * p.1) := by
      rw [Complex.norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re,
        Complex.norm_exp]
      congr 2; simp [neg_mul]
    have h_g_norm : ‖((Real.sin (p.2 * p.1) / (Real.exp (2 * Real.pi * p.2) - 1) : ℝ) : ℂ)‖ ≤
        p.1 * (p.2 / (Real.exp (2 * Real.pi * p.2) - 1)) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hsubpos]
      have hsin : |Real.sin (p.2 * p.1)| ≤ p.2 * p.1 := by
        calc |Real.sin (p.2 * p.1)| ≤ |p.2 * p.1| := Real.abs_sin_le_abs
          _ = p.2 * p.1 := abs_of_pos (mul_pos hy ht)
      calc |Real.sin (p.2 * p.1)| / (Real.exp (2 * Real.pi * p.2) - 1)
          ≤ (p.2 * p.1) / (Real.exp (2 * Real.pi * p.2) - 1) := by gcongr
        _ = p.1 * (p.2 / (Real.exp (2 * Real.pi * p.2) - 1)) := by ring
    have h_rpow_eq : p.1 ^ (s.re - 1) * p.1 = p.1 ^ s.re := by
      calc p.1 ^ (s.re - 1) * p.1 = p.1 ^ (s.re - 1) * p.1 ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = p.1 ^ ((s.re - 1) + 1) := (Real.rpow_add ht _ _).symm
        _ = p.1 ^ s.re := by congr 1; ring
    have h_prod_nonneg : 0 ≤ (p.1 ^ s.re * Real.exp (-M * p.1)) *
        (p.2 / (Real.exp (2 * Real.pi * p.2) - 1)) := by
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
        (div_nonneg hy.le hsubpos.le)
    rw [Function.uncurry_apply_pair, Complex.norm_mul, h_f_norm]
    calc (p.1 ^ (s.re - 1) * Real.exp (-M * p.1)) *
          ‖((Real.sin (p.2 * p.1) / (Real.exp (2 * Real.pi * p.2) - 1) : ℝ) : ℂ)‖
        ≤ (p.1 ^ (s.re - 1) * Real.exp (-M * p.1)) *
            (p.1 * (p.2 / (Real.exp (2 * Real.pi * p.2) - 1))) := by gcongr
      _ = ((p.1 ^ (s.re - 1) * p.1) * Real.exp (-M * p.1)) *
            (p.2 / (Real.exp (2 * Real.pi * p.2) - 1)) := by ring
      _ = (p.1 ^ s.re * Real.exp (-M * p.1)) *
            (p.2 / (Real.exp (2 * Real.pi * p.2) - 1)) := by rw [h_rpow_eq]
  have h_swap := MeasureTheory.integral_integral_swap hK_int
  have h_side_y : ∀ y ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), K t y =
      Complex.Gamma s * apIntegrand M s y := by
    intro y _
    have h_pt : ∀ t : ℝ, K t y =
        ((Real.exp (2 * Real.pi * y) - 1)⁻¹ : ℝ) *
          (((t : ℂ) ^ (s - 1) * Complex.exp (-(zPlus M (-y)) * (t : ℂ)) -
            (t : ℂ) ^ (s - 1) * Complex.exp (-(zPlus M y) * (t : ℂ))) / (2 * Complex.I)) := by
      intro t
      have hsin : ((Real.sin (y * t) : ℝ) : ℂ) =
          (Complex.exp ((y * t : ℝ) * Complex.I) - Complex.exp (-((y * t : ℝ) : ℂ) * Complex.I)) /
            (2 * Complex.I) := by
        have h1 := Complex.exp_mul_I ((y * t : ℝ) : ℂ)
        have h2 := Complex.exp_mul_I (-((y * t : ℝ) : ℂ))
        rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h2
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at h1
        rw [h1, h2]
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hI]
        ring
      have he1 : Complex.exp (-(M : ℂ) * (t : ℂ)) * Complex.exp ((y * t : ℝ) * Complex.I) =
          Complex.exp (-(zPlus M (-y)) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; simp [zPlus]; ring
      have he2 : Complex.exp (-(M : ℂ) * (t : ℂ)) * Complex.exp (-((y * t : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(zPlus M y) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; simp [zPlus]; ring
      dsimp only [K]
      rw [Complex.ofReal_div, hsin, div_eq_mul_inv _ (((Real.exp (2 * Real.pi * y) - 1 : ℝ) : ℂ)),
        ← Complex.ofReal_inv]
      have halg : ∀ a b c d e : ℂ,
          a * b * ((c - d) / (2 * Complex.I) * e) =
            e * ((a * (b * c) - a * (b * d)) / (2 * Complex.I)) := fun _ _ _ _ _ => by ring
      rw [halg, he1, he2]
    simp_rw [h_pt]
    rw [integral_const_mul, integral_div]
    have hint1 := integrableOn_cpow_mul_cexp_neg hs0 (by simp [zPlus, hMpos]) (w := zPlus M (-y))
    have hint2 := integrableOn_cpow_mul_cexp_neg hs0 (by simp [zPlus, hMpos]) (w := zPlus M y)
    rw [integral_sub hint1 hint2,
      integral_cpow_mul_cexp_neg_mul_Ioi hs0 (by simp [zPlus, hMpos]),
      integral_cpow_mul_cexp_neg_mul_Ioi hs0 (by simp [zPlus, hMpos])]
    dsimp only [apIntegrand]
    ring
  have h_rhs_y : 2 * ∫ y in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), K t y =
      Complex.Gamma s * (2 * ∫ y in Ioi (0 : ℝ), apIntegrand M s y) := by
    rw [setIntegral_congr_fun measurableSet_Ioi h_side_y, integral_const_mul]
    ring
  have h_side_t : ∀ t ∈ Ioi (0 : ℝ), 2 * ∫ y in Ioi (0 : ℝ), K t y =
      (t : ℂ) ^ (s - 1) * Complex.exp (-(M : ℂ) * (t : ℂ)) *
        (((1 / (Real.exp t - 1) + 1 / 2 - 1 / t : ℝ) : ℂ)) := by
    intro t ht
    rw [mem_Ioi] at ht
    have h_inner : ∫ y in Ioi (0 : ℝ), K t y =
        ((t : ℂ) ^ (s - 1) * Complex.exp (-(M : ℂ) * (t : ℂ))) *
          ∫ y in Ioi (0 : ℝ), ((Real.sin (y * t) / (Real.exp (2 * Real.pi * y) - 1) : ℝ) : ℂ) := by
      dsimp only [K]; exact integral_const_mul _ _
    have h_real_int : (∫ y in Ioi (0 : ℝ),
        ((Real.sin (y * t) / (Real.exp (2 * Real.pi * y) - 1) : ℝ) : ℂ)) =
        ((∫ y in Ioi (0 : ℝ), Real.sin (y * t) / (Real.exp (2 * Real.pi * y) - 1) : ℝ) : ℂ) :=
      integral_ofReal
    rw [h_inner, h_real_int]
    have hsin := integral_sin_div_exp_sub_one_Ioi ht
    calc 2 * ((t : ℂ) ^ (s - 1) * Complex.exp (-(M : ℂ) * (t : ℂ)) *
          ((∫ y in Ioi (0 : ℝ), Real.sin (y * t) / (Real.exp (2 * Real.pi * y) - 1) : ℝ) : ℂ))
        = ((t : ℂ) ^ (s - 1) * Complex.exp (-(M : ℂ) * (t : ℂ))) *
            (((2 * ∫ y in Ioi (0 : ℝ), Real.sin (y * t) / (Real.exp (2 * Real.pi * y) - 1) : ℝ) : ℂ)) := by
          push_cast; ring
      _ = (t : ℂ) ^ (s - 1) * Complex.exp (-(M : ℂ) * (t : ℂ)) *
            (((1 / (Real.exp t - 1) + 1 / 2 - 1 / t : ℝ) : ℂ)) := by rw [hsin]
  let T1 : ℝ → ℂ := fun t => (t : ℂ) ^ (s - 1) * ((Real.exp (-M * t) / (Real.exp t - 1) : ℝ) : ℂ)
  let T2 : ℝ → ℂ := fun t => (1 / 2 : ℂ) * ((t : ℂ) ^ (s - 1) * Complex.exp (-(M : ℂ) * (t : ℂ)))
  let T3 : ℝ → ℂ := fun t => (t : ℂ) ^ ((s - 1) - 1) * Complex.exp (-(M : ℂ) * (t : ℂ))
  have h_T1_int : IntegrableOn T1 (Ioi 0) := by
    have hbound : IntegrableOn (fun t : ℝ => t ^ ((s.re - 1) - 1) * Real.exp (-M * t)) (Ioi 0) :=
      integrableOn_real_rpow_mul_exp_neg hsm1_re hMpos
    have hmeas : AEStronglyMeasurable T1 (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      rw [mem_Ioi] at ht
      have h1 : ContinuousAt (fun u : ℝ => (u : ℂ) ^ (s - 1)) t :=
        Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [ht])))
      have h2 : ContinuousAt (fun u : ℝ => ((Real.exp (-M * u) / (Real.exp u - 1) : ℝ) : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp <|
          ContinuousAt.div (by fun_prop) (by fun_prop)
            (ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)))
      exact (h1.mul h2).continuousWithinAt
    refine Integrable.mono' hbound hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    have hsubpos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
    have hexp_ge : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    have hpow : t ^ (s.re - 1) / t = t ^ ((s.re - 1) - 1) := by
      have h1 := Real.rpow_sub ht (s.re - 1) 1
      rw [Real.rpow_one] at h1
      exact h1.symm
    dsimp only [T1]
    rw [Complex.norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hsubpos.le)]
    calc t ^ (s.re - 1) * (Real.exp (-M * t) / (Real.exp t - 1))
        ≤ t ^ (s.re - 1) * (Real.exp (-M * t) / t) := by gcongr
      _ = (t ^ (s.re - 1) / t) * Real.exp (-M * t) := by ring
      _ = t ^ ((s.re - 1) - 1) * Real.exp (-M * t) := by rw [hpow]
  have h_T2_int : IntegrableOn T2 (Ioi 0) :=
    (integrableOn_cpow_mul_cexp_neg hs0 (by simpa)).const_mul (1 / 2 : ℂ)
  have h_T3_int : IntegrableOn T3 (Ioi 0) :=
    integrableOn_cpow_mul_cexp_neg hsm1_re (by simpa)
  have h_eq_t : ∀ t ∈ Ioi (0 : ℝ),
      2 * ∫ y in Ioi (0 : ℝ), K t y = (T1 t + T2 t) - T3 t := by
    intro t ht
    rw [h_side_t t ht]
    rw [mem_Ioi] at ht
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hpow3 : (t : ℂ) ^ ((s - 1) - 1) = (t : ℂ) ^ (s - 1) / (t : ℂ) := by
      rw [Complex.cpow_sub _ _ htc, Complex.cpow_one]
    have hexp_c : Complex.exp (-(M : ℂ) * (t : ℂ)) = ((Real.exp (-M * t) : ℝ) : ℂ) := by
      rw [show (-(M : ℂ) * (t : ℂ)) = (((-M * t : ℝ) : ℂ)) by push_cast; ring, Complex.ofReal_exp]
    dsimp only [T1, T2, T3]
    rw [hpow3, hexp_c]
    push_cast
    ring
  have h_T1_eval : ∫ t in Ioi (0 : ℝ), T1 t =
      Complex.Gamma s * ∑' k : ℕ, ((k : ℂ) + (M : ℂ) + 1) ^ (-s) := by
    let F_mel : ℝ → ℂ := fun t => ((Real.exp (-M * t) / (Real.exp t - 1) : ℝ) : ℂ)
    have hmel := hasSum_mellin (ι := ℕ) (a := fun _ => (1 : ℂ))
      (p := fun k : ℕ => (k : ℝ) + M + 1) (F := F_mel) (s := s)
      (fun k => Or.inr (by positivity)) hs0
      (fun t ht => by
        rw [mem_Ioi] at ht
        have hr1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hgeo := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left
          (Real.exp (-(M + 1) * t))
        have hne1 : 1 - Real.exp (-t) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1)
        have hne2 : Real.exp t - 1 ≠ 0 :=
          ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))
        have hrel : Real.exp (-(M + 1) * t) * (1 - Real.exp (-t))⁻¹ =
            Real.exp (-M * t) / (Real.exp t - 1) := by
          have hadd : Real.exp (-(M + 1) * t) = Real.exp (-M * t) * Real.exp (-t) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hadd, Real.exp_neg]
          field_simp [hne1, hne2, (Real.exp_pos t).ne']
        have hgeo_r : HasSum (fun k : ℕ => Real.exp (-((k : ℝ) + M + 1) * t))
            (Real.exp (-M * t) / (Real.exp t - 1)) := by
          rw [← hrel]
          refine hgeo.congr_fun fun k => ?_
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        have hc := Complex.ofRealCLM.hasSum hgeo_r
        refine hc.congr_fun fun k => ?_
        simp)
      (by
        have hsum_base : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ s.re)⁻¹) :=
          (Real.summable_nat_rpow_inv.mpr hs1).comp_injective Nat.succ_injective
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hsum_base
        rw [norm_one, one_div]
        gcongr
        push_cast
        linarith)
    have hmel_eq : mellin F_mel s = ∫ t in Ioi (0 : ℝ), T1 t := by
      dsimp only [mellin]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [smul_eq_mul]
    rw [← hmel_eq, ← hmel.tsum_eq]
    have hterm : ∀ k : ℕ, Complex.Gamma s * 1 / (((k : ℝ) + M + 1 : ℝ) : ℂ) ^ s =
        Complex.Gamma s * ((k : ℂ) + (M : ℂ) + 1) ^ (-s) := by
      intro k
      have hk_eq : (((k : ℝ) + M + 1 : ℝ) : ℂ) = (k : ℂ) + (M : ℂ) + 1 := by
        push_cast; ring
      rw [hk_eq, mul_one, div_eq_mul_inv, Complex.cpow_neg]
    simp_rw [hterm, tsum_mul_left]
  have h_T2_eval : ∫ t in Ioi (0 : ℝ), T2 t = Complex.Gamma s * ((M : ℂ) ^ (-s) / 2) := by
    dsimp only [T2]
    rw [integral_const_mul, integral_cpow_mul_cexp_neg_mul_Ioi hs0 (by simp [hMpos])]
    ring
  have h_T3_eval : ∫ t in Ioi (0 : ℝ), T3 t = Complex.Gamma s * ((M : ℂ) ^ (1 - s) / (s - 1)) := by
    dsimp only [T3]
    rw [integral_cpow_mul_cexp_neg_mul_Ioi hsm1_re (by simp [hMpos])]
    have hgamma : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
      simpa using Complex.Gamma_add_one (s - 1) hsm1_ne
    rw [hgamma, show -(s - 1) = 1 - s by ring]
    field_simp [hsm1_ne]
  have h_lhs_t : 2 * ∫ t in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), K t y =
      Complex.Gamma s * ((∑' k : ℕ, ((k : ℂ) + (M : ℂ) + 1) ^ (-s)) +
        ((M : ℂ) ^ (-s) / 2) - ((M : ℂ) ^ (1 - s) / (s - 1))) := by
    have h_add_int : IntegrableOn (fun t : ℝ => T1 t + T2 t) (Ioi 0) := h_T1_int.add h_T2_int
    rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi h_eq_t,
      integral_sub h_add_int h_T3_int, integral_add h_T1_int h_T2_int,
      h_T1_eval, h_T2_eval, h_T3_eval]
    ring
  have h_gam_eq : Complex.Gamma s * (2 * ∫ y in Ioi (0 : ℝ), apIntegrand M s y) =
      Complex.Gamma s * ((∑' k : ℕ, ((k : ℂ) + (M : ℂ) + 1) ^ (-s)) +
        ((M : ℂ) ^ (-s) / 2) - ((M : ℂ) ^ (1 - s) / (s - 1))) := by
    calc Complex.Gamma s * (2 * ∫ y in Ioi (0 : ℝ), apIntegrand M s y)
        = 2 * ∫ y in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), K t y := h_rhs_y.symm
      _ = 2 * ∫ t in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), K t y := by rw [h_swap]
      _ = Complex.Gamma s * _ := h_lhs_t
  have h_ap_eq : 2 * ∫ y in Ioi (0 : ℝ), apIntegrand M s y =
      (∑' k : ℕ, ((k : ℂ) + (M : ℂ) + 1) ^ (-s)) +
        ((M : ℂ) ^ (-s) / 2) - ((M : ℂ) ^ (1 - s) / (s - 1)) :=
    mul_left_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hs0) h_gam_eq
  have hsum_tail : Summable (fun k : ℕ => ((k : ℂ) + (N : ℂ) + 1) ^ (-s)) := by
    have hnorm : Summable (fun k : ℕ => ‖((k : ℂ) + (N : ℂ) + 1) ^ (-s)‖) := by
      have hbase := (Real.summable_nat_rpow_inv.mpr hs1).comp_injective
        (fun a b (hab : a + N + 1 = b + N + 1) => by omega)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hbase
      have hcast : ((k : ℂ) + (N : ℂ) + 1) = ((((k + N + 1 : ℕ) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hcast, norm_cpow_neg_of_pos (by positivity), Real.rpow_neg (by positivity)]
      exact le_rfl
    exact hnorm.of_norm
  have hsplit := hsum_tail.tsum_eq_zero_add
  have hM_shift : (∑' k : ℕ, (((k + 1 : ℕ) : ℂ) + (N : ℂ) + 1) ^ (-s)) =
      ∑' k : ℕ, ((k : ℂ) + (M : ℂ) + 1) ^ (-s) := by
    refine tsum_congr fun k => ?_
    congr 1; dsimp only [M]; push_cast; ring
  have hzeta := riemannZeta_sub_sum_Icc_eq_tsum hs1 N
  have hzero : (((0 : ℕ) : ℂ) + (N : ℂ) + 1) ^ (-s) = (M : ℂ) ^ (-s) := by
    dsimp only [M]; push_cast; ring
  have hsub_eq : riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
      (M : ℂ) ^ (-s) + ∑' k : ℕ, ((k : ℂ) + (M : ℂ) + 1) ^ (-s) := by
    rw [hzeta, hsplit, hzero, hM_shift]
  dsimp only [apRHS]
  linear_combination hsub_eq - h_ap_eq

lemma abel_plana_eq {N : ℕ} {s : ℂ} (hs : s ≠ 1) : riemannZeta s = apRHS N s := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
  have h3 : (3 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have h_open_re : {z : ℂ | 2 < z.re} ∈ 𝓝 (3 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
  exact analyticOn_riemannZeta.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_apRHS N) hpc h3
    (Filter.eventually_of_mem h_open_re fun _ hz => abel_plana_eq_of_two_lt_re hz) hs

/-! ### Part 4: Uniform Case B Bound (`0 ≤ s.re < 2 * M`, `|s.im| ≤ 6 * x`) and Final Theorem -/

lemma norm_bridge_div_le {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hs : s ≠ 1) (hsre : 0 ≤ s.re) :
    ‖((((⌊x⌋₊ : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) - (x : ℂ) ^ (1 - s)) / (s - 1)‖ ≤ x ^ (-s.re) := by
  set M : ℝ := (⌊x⌋₊ : ℝ) + 1
  have hMx : x < M := Nat.lt_floor_add_one x
  have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hMsub : M - x ≤ 1 := by
    have hf : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxp.le
    dsimp only [M]; linarith
  have hs_neg : -s ≠ -1 := fun h => hs (by linear_combination -h)
  have h0_not : (0 : ℝ) ∉ Set.uIcc x M := by
    rw [Set.uIcc_of_le hMx.le, Set.mem_Icc]
    rintro ⟨h1, _⟩
    linarith
  have hic := integral_cpow (a := x) (b := M) (r := -s) (Or.inr ⟨hs_neg, h0_not⟩)
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have heq : (((M : ℂ) ^ (1 - s) - (x : ℂ) ^ (1 - s)) / (s - 1)) =
      -(∫ u in x..M, (u : ℂ) ^ (-s)) := by
    rw [hic, show -s + 1 = 1 - s by ring]
    field_simp [hs1, h1s]
    ring
  rw [heq, norm_neg]
  have h_norm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := M)
    (C := x ^ (-s.re)) (f := fun u : ℝ => (u : ℂ) ^ (-s)) fun u hu => by
      rw [Set.uIoc_of_le hMx.le, Set.mem_Ioc] at hu
      have hup : 0 < u := lt_trans hxp hu.1
      rw [norm_cpow_neg_of_pos hup s]
      exact Real.rpow_le_rpow_of_nonpos hxp hu.1.le (by linarith)
  have h_abs : |M - x| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    exact hMsub
  calc ‖∫ u in x..M, (u : ℂ) ^ (-s)‖ ≤ x ^ (-s.re) * |M - x| := h_norm_int
    _ ≤ x ^ (-s.re) * 1 := by gcongr
    _ = x ^ (-s.re) := mul_one _

lemma zPlus_arg_pos_eq_arctan {M y : ℝ} (hM : 0 < M) (hy : 0 < y) :
    (zPlus M y).arg = Real.arctan (y / M) := by
  have htan : Real.tan (zPlus M y).arg = Real.tan (Real.arctan (y / M)) := by
    rw [Complex.tan_arg, zPlus_im, zPlus_re, Real.tan_arctan]
  have habs : |(zPlus M y).arg| ≤ Real.pi / 2 := abs_arg_zPlus_le hM.le y
  have hne_pi : (zPlus M y).arg ≠ Real.pi / 2 := by
    intro h
    rw [h, Real.tan_eq_sin_div_cos, Real.cos_pi_div_two, div_zero, Real.tan_arctan] at htan
    have hpos : 0 < y / M := by positivity
    linarith
  have hne_neg_pi : (zPlus M y).arg ≠ -(Real.pi / 2) := by
    intro h
    rw [h, Real.tan_neg, Real.tan_eq_sin_div_cos, Real.cos_pi_div_two, div_zero, neg_zero,
      Real.tan_arctan] at htan
    have hpos : 0 < y / M := by positivity
    linarith
  have hz_mem : (zPlus M y).arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rcases abs_le.mp habs with ⟨h1, h2⟩
    exact ⟨lt_of_le_of_ne h1 hne_neg_pi.symm, lt_of_le_of_ne h2 hne_pi⟩
  have ha_mem : Real.arctan (y / M) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, Real.arctan_nonneg.mpr (show 0 ≤ y / M by positivity)],
      Real.arctan_lt_pi_div_two _⟩
  exact Real.strictMonoOn_tan.injOn hz_mem ha_mem htan

lemma zPlus_arg_neg_eq_neg_arctan {M y : ℝ} (hM : 0 < M) (hy : 0 < y) :
    (zPlus M (-y)).arg = -Real.arctan (y / M) := by
  have htan : Real.tan (zPlus M (-y)).arg = Real.tan (-Real.arctan (y / M)) := by
    rw [Complex.tan_arg, zPlus_im, zPlus_re, Real.tan_neg, Real.tan_arctan]; ring
  have habs : |(zPlus M (-y)).arg| ≤ Real.pi / 2 := abs_arg_zPlus_le hM.le (-y)
  have hne_pi : (zPlus M (-y)).arg ≠ Real.pi / 2 := by
    intro h
    rw [h, Real.tan_eq_sin_div_cos, Real.cos_pi_div_two, div_zero,
      Real.tan_neg, Real.tan_arctan] at htan
    have hpos : 0 < y / M := by positivity
    linarith
  have hne_neg_pi : (zPlus M (-y)).arg ≠ -(Real.pi / 2) := by
    intro h
    rw [h, Real.tan_neg, Real.tan_eq_sin_div_cos, Real.cos_pi_div_two, div_zero, neg_zero,
      Real.tan_neg, Real.tan_arctan] at htan
    have hpos : 0 < y / M := by positivity
    linarith
  have hz_mem : (zPlus M (-y)).arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rcases abs_le.mp habs with ⟨h1, h2⟩
    exact ⟨lt_of_le_of_ne h1 hne_neg_pi.symm, lt_of_le_of_ne h2 hne_pi⟩
  have ha_mem : -Real.arctan (y / M) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨neg_lt_neg (Real.arctan_lt_pi_div_two _),
      by linarith [Real.pi_pos, Real.arctan_nonneg.mpr (show 0 ≤ y / M by positivity)]⟩
  exact Real.strictMonoOn_tan.injOn hz_mem ha_mem htan

lemma norm_zPlus_cpow_diff_le {M : ℝ} (hM : 0 < M) {s : ℂ} (hsre0 : 0 ≤ s.re)
    (hsreM : s.re ≤ 2 * M) (hsim : |s.im| ≤ 6 * M) {y : ℝ} (hy : 0 < y) :
    ‖zPlus M (-y) ^ (-s) - zPlus M y ^ (-s)‖ ≤
      M ^ (-s.re) * (2 * Real.sinh (6 * y) + 2 * min (2 * y) 1) := by
  set θ : ℝ := Real.arctan (y / M)
  have hθ0 : 0 ≤ θ := Real.arctan_nonneg.mpr (by positivity)
  have hθ_pi : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hθ_le : θ ≤ y / M := by
    calc θ ≤ Real.tan θ := Real.le_tan hθ0 hθ_pi
      _ = y / M := Real.tan_arctan _
  have hR_norm_eq : ‖zPlus M (-y)‖ = ‖zPlus M y‖ := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [zPlus_re, zPlus_im]
    ring
  set R : ℝ := ‖zPlus M y‖
  have hRM : M ≤ R := le_norm_zPlus hM.le y
  have hRpos : 0 < R := lt_of_lt_of_le hM hRM
  set L : ℝ := Real.log R
  set σ : ℝ := s.re
  set t : ℝ := s.im
  set a : ℝ := t * θ
  set b : ℝ := σ * θ
  have hlog_pos : Complex.log (zPlus M y) = (L : ℂ) + (θ : ℂ) * Complex.I := by
    rw [← Complex.re_add_im (Complex.log (zPlus M y)), Complex.log_re, Complex.log_im,
      zPlus_arg_pos_eq_arctan hM hy]
  have hlog_neg : Complex.log (zPlus M (-y)) = (L : ℂ) + (-θ : ℂ) * Complex.I := by
    rw [← Complex.re_add_im (Complex.log (zPlus M (-y))), Complex.log_re, Complex.log_im,
      hR_norm_eq, zPlus_arg_neg_eq_neg_arctan hM hy]
    push_cast; ring
  let w₀ : ℂ := ((-σ * L : ℝ) : ℂ) + ((-(t * L) : ℝ) : ℂ) * Complex.I
  have h_cpow_neg : zPlus M (-y) ^ (-s) =
      Complex.exp w₀ * Complex.exp (((-a : ℝ) : ℂ) + (b : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (zPlus_ne_zero hM (-y)), ← Complex.exp_add, hlog_neg]
    congr 1
    apply Complex.ext <;> simp [w₀, a, b, σ, t, Complex.mul_re, Complex.mul_im] <;> ring
  have h_cpow_pos : zPlus M y ^ (-s) =
      Complex.exp w₀ * Complex.exp (((a : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (zPlus_ne_zero hM y), ← Complex.exp_add, hlog_pos]
    congr 1
    apply Complex.ext <;> simp [w₀, a, b, σ, t, Complex.mul_re, Complex.mul_im] <;> ring
  have hw₀ : ‖Complex.exp w₀‖ ≤ M ^ (-σ) := by
    rw [Complex.norm_exp]
    have hre : w₀.re = -σ * L := by simp [w₀]
    rw [hre, mul_comm (-σ) L, ← Real.rpow_def_of_pos hRpos]
    exact Real.rpow_le_rpow_of_nonpos hM hRM (by linarith)
  let D : ℂ := Complex.exp (((-a : ℝ) : ℂ) + (b : ℂ) * Complex.I) -
    Complex.exp (((a : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * Complex.I)
  have hDre : D.re = -(2 * Real.sinh a) * Real.cos b := by
    dsimp only [D]
    rw [Complex.sub_re, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul,
      Real.sinh_eq]
    ring
  have hDim : D.im = 2 * Real.cosh a * Real.sin b := by
    dsimp only [D]
    rw [Complex.sub_im, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one,
      Real.cosh_eq]
    ring
  have hcosh_sub_sinh : Real.cosh a ^ 2 - Real.sinh a ^ 2 = 1 := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have hex : Real.exp a * Real.exp (-a) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [show ((Real.exp a + Real.exp (-a)) / 2) ^ 2 -
        ((Real.exp a - Real.exp (-a)) / 2) ^ 2 = Real.exp a * Real.exp (-a) by ring]
  have hD_sq : ‖D‖ ^ 2 ≤ (2 * |Real.sinh a| + 2 * |Real.sin b|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hDre, hDim]
    have hid : (-(2 * Real.sinh a) * Real.cos b) * (-(2 * Real.sinh a) * Real.cos b) +
        (2 * Real.cosh a * Real.sin b) * (2 * Real.cosh a * Real.sin b) =
        4 * Real.sinh a ^ 2 * (Real.cos b ^ 2 + Real.sin b ^ 2) +
          4 * (Real.cosh a ^ 2 - Real.sinh a ^ 2) * Real.sin b ^ 2 := by ring
    rw [hid, Real.cos_sq_add_sin_sq b, hcosh_sub_sinh, mul_one, mul_one]
    have hsq1 : Real.sinh a ^ 2 = |Real.sinh a| ^ 2 := (sq_abs _).symm
    have hsq2 : Real.sin b ^ 2 = |Real.sin b| ^ 2 := (sq_abs _).symm
    rw [hsq1, hsq2]
    nlinarith [abs_nonneg (Real.sinh a), abs_nonneg (Real.sin b)]
  have hD_le : ‖D‖ ≤ 2 * |Real.sinh a| + 2 * |Real.sin b| := by
    have hrhs : 0 ≤ 2 * |Real.sinh a| + 2 * |Real.sin b| := by positivity
    exact le_of_sq_le_sq hD_sq hrhs
  have ha_abs : |a| ≤ 6 * y := by
    dsimp only [a]
    rw [abs_mul, abs_of_nonneg hθ0]
    calc |t| * θ ≤ (6 * M) * (y / M) := mul_le_mul hsim hθ_le hθ0 (by positivity)
      _ = 6 * y := by field_simp [hM.ne']
  have hsinh_le : 2 * |Real.sinh a| ≤ 2 * Real.sinh (6 * y) := by
    rw [Real.sinh_eq, Real.sinh_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h_abs : |Real.exp a - Real.exp (-a)| ≤ Real.exp (6 * y) - Real.exp (-(6 * y)) := by
      rcases le_total a 0 with ha0 | ha0
      · have h1 : Real.exp a ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
        rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
        have he1 : Real.exp (-a) ≤ Real.exp (6 * y) :=
          Real.exp_le_exp.mpr (by linarith [neg_le_abs a])
        have he2 : Real.exp (-(6 * y)) ≤ Real.exp a :=
          Real.exp_le_exp.mpr (by linarith [abs_le.mp ha_abs])
        linarith
      · have h1 : Real.exp (-a) ≤ Real.exp a := Real.exp_le_exp.mpr (by linarith)
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        have he1 : Real.exp a ≤ Real.exp (6 * y) :=
          Real.exp_le_exp.mpr (by linarith [le_abs_self a])
        have he2 : Real.exp (-(6 * y)) ≤ Real.exp (-a) :=
          Real.exp_le_exp.mpr (by linarith [abs_le.mp ha_abs])
        linarith
    linarith
  have hsin_le : 2 * |Real.sin b| ≤ 2 * min (2 * y) 1 := by
    have hb1 : |Real.sin b| ≤ 2 * y := by
      calc |Real.sin b| ≤ |b| := Real.abs_sin_le_abs
        _ = σ * θ := by dsimp only [b]; rw [abs_of_nonneg (mul_nonneg hsre0 hθ0)]
        _ ≤ (2 * M) * (y / M) := mul_le_mul hsreM hθ_le hθ0 (by positivity)
        _ = 2 * y := by field_simp [hM.ne']
    have hb2 : |Real.sin b| ≤ 1 := Real.abs_sin_le_one b
    gcongr
    exact le_min hb1 hb2
  have h_eq : zPlus M (-y) ^ (-s) - zPlus M y ^ (-s) = Complex.exp w₀ * D := by
    rw [h_cpow_neg, h_cpow_pos]; dsimp only [D]; ring
  rw [h_eq, Complex.norm_mul]
  calc ‖Complex.exp w₀‖ * ‖D‖
      ≤ M ^ (-σ) * (2 * |Real.sinh a| + 2 * |Real.sin b|) := by gcongr
    _ ≤ M ^ (-σ) * (2 * Real.sinh (6 * y) + 2 * min (2 * y) 1) := by gcongr

noncomputable def kernA (y : ℝ) : ℝ := 2 * Real.sinh (6 * y) / (Real.exp (2 * Real.pi * y) - 1)
noncomputable def kernB (y : ℝ) : ℝ := 2 * min (2 * y) 1 / (Real.exp (2 * Real.pi * y) - 1)

lemma integral_exp_neg_mul_Ioi {α c : ℝ} (hα : 0 < α) :
    ∫ y in Ioi c, Real.exp (-α * y) = Real.exp (-α * c) / α := by
  have h := MeasureTheory.integral_comp_mul_left_Ioi (fun u => Real.exp (-u)) c hα
  simp only [smul_eq_mul] at h
  have heq : (fun y : ℝ => Real.exp (-(α * y))) = fun y => Real.exp (-α * y) := by
    ext y; rw [neg_mul]
  rw [← heq, h, integral_exp_neg_Ioi (α * c), neg_mul, div_eq_inv_mul]

lemma integrableOn_exp_neg_mul_Ioi {α c : ℝ} (hα : 0 < α) :
    IntegrableOn (fun y : ℝ => Real.exp (-α * y)) (Ioi c) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun u => Real.exp (-u)) c hα).mpr
    (integrableOn_exp_neg_Ioi (α * c))
  simpa [neg_mul] using h

lemma two_sinh_le_six_div_pi_mul_exp {y : ℝ} (hy : 0 ≤ y) :
    2 * Real.sinh (6 * y) ≤ (6 / Real.pi) * (Real.exp (2 * Real.pi * y) - 1) := by
  let φ : ℝ → ℝ := fun u =>
    (6 / Real.pi) * (Real.exp (2 * Real.pi * u) - 1) - (Real.exp (6 * u) - Real.exp (-6 * u))
  have hφ_cont : Continuous φ := by unfold φ; fun_prop
  have hφ_deriv : ∀ u ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt φ
        (12 * Real.exp (2 * Real.pi * u) - 6 * Real.exp (6 * u) - 6 * Real.exp (-6 * u))
        (interior (Ici (0 : ℝ))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => (6 / Real.pi) * (Real.exp (2 * Real.pi * x) - 1))
        ((6 / Real.pi) * (Real.exp (2 * Real.pi * u) * (2 * Real.pi))) u := by
      have he := (Real.hasDerivAt_exp (2 * Real.pi * u)).comp u
        (by simpa using (hasDerivAt_id u).const_mul (2 * Real.pi))
      exact ((he.sub_const 1).const_mul (6 / Real.pi))
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (6 * x)) (Real.exp (6 * u) * 6) u :=
      (Real.hasDerivAt_exp (6 * u)).comp u (by simpa using (hasDerivAt_id u).const_mul 6)
    have h3l : HasDerivAt (fun x : ℝ => (-6 : ℝ) * x) (-6) u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul (-6)
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (-6 * x)) (Real.exp (-6 * u) * (-6)) u :=
      (Real.hasDerivAt_exp (-6 * u)).comp u h3l
    have hd := (h1.sub (h2.sub h3)).hasDerivWithinAt (s := interior (Ici (0 : ℝ)))
    refine hd.congr_deriv ?_
    have hpne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpne]
    ring
  have hφ_nonneg : ∀ u ∈ interior (Ici (0 : ℝ)),
      0 ≤ 12 * Real.exp (2 * Real.pi * u) - 6 * Real.exp (6 * u) - 6 * Real.exp (-6 * u) := by
    intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have he1 : Real.exp (6 * u) ≤ Real.exp (2 * Real.pi * u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have he2 : Real.exp (-6 * u) ≤ Real.exp (2 * Real.pi * u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hmono : MonotoneOn φ (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hφ_cont.continuousOn hφ_deriv hφ_nonneg
  have h0_le := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at h0_le
  dsimp only [φ] at h0_le
  rw [Real.sinh_eq]
  linarith [show 2 * ((Real.exp (6 * y) - Real.exp (-(6 * y))) / 2) =
    Real.exp (6 * y) - Real.exp (-6 * y) by ring]

lemma integrableOn_kernA : IntegrableOn kernA (Ioi 0) := by
  have hmeas : AEStronglyMeasurable kernA (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro y hy
    rw [mem_Ioi] at hy
    have hnum : ContinuousAt (fun x : ℝ => 2 * Real.sinh (6 * x)) y :=
      (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).continuousAt
    have hden : ContinuousAt (fun x : ℝ => Real.exp (2 * Real.pi * x) - 1) y := by fun_prop
    exact (hnum.div hden
      (ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))))).continuousWithinAt
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by
    have hpi0 : (31415 / 10000 : ℝ) = 3.1415 := by norm_num
    rw [hpi0]; exact Real.pi_gt_d4
  set α : ℝ := 283 / 1000
  have hα : 0 < α := by positivity
  set C : ℝ := max (6 / Real.pi * Real.exp 1) 2
  have hbound : IntegrableOn (fun y : ℝ => C * Real.exp (-α * y)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi hα).const_mul C
  refine Integrable.mono' hbound hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [mem_Ioi] at hy
  have h2piy : 0 < 2 * Real.pi * y := by positivity
  have hsubpos : 0 < Real.exp (2 * Real.pi * y) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr h2piy)
  have hsinh0 : 0 ≤ Real.sinh (6 * y) := by
    rw [Real.sinh_eq]
    have : Real.exp (-(6 * y)) ≤ Real.exp (6 * y) := Real.exp_le_exp.mpr (by linarith)
    linarith
  dsimp only [kernA]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) hsubpos.le)]
  rcases le_or_gt y 1 with hy1 | hy1
  · have h1 : kernA y ≤ 6 / Real.pi :=
      (div_le_iff₀ hsubpos).mpr (two_sinh_le_six_div_pi_mul_exp hy.le)
    have h2 : 1 ≤ Real.exp 1 * Real.exp (-α * y) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by dsimp only [α]; linarith)
    calc kernA y ≤ 6 / Real.pi := h1
      _ = (6 / Real.pi) * 1 := (mul_one _).symm
      _ ≤ (6 / Real.pi) * (Real.exp 1 * Real.exp (-α * y)) := by gcongr
      _ = (6 / Real.pi * Real.exp 1) * Real.exp (-α * y) := by ring
      _ ≤ C * Real.exp (-α * y) := by gcongr; exact le_max_left _ _
  · have h2s : 2 * Real.sinh (6 * y) ≤ Real.exp (6 * y) := by
      rw [Real.sinh_eq]; linarith [Real.exp_pos (-(6 * y))]
    have hinv := inv_exp_two_pi_sub_one_le hy1
    have hexp_cmp : Real.exp (6 * y) * Real.exp (-(2 * Real.pi * y)) ≤ Real.exp (-α * y) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [α]; nlinarith
    calc kernA y = (2 * Real.sinh (6 * y)) * (Real.exp (2 * Real.pi * y) - 1)⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.exp (6 * y) * (2 * Real.exp (-(2 * Real.pi * y))) := by gcongr
      _ = 2 * (Real.exp (6 * y) * Real.exp (-(2 * Real.pi * y))) := by ring
      _ ≤ 2 * Real.exp (-α * y) := by gcongr
      _ ≤ C * Real.exp (-α * y) := by gcongr; exact le_max_right _ _

lemma integrableOn_kernB : IntegrableOn kernB (Ioi 0) := by
  have hmeas : AEStronglyMeasurable kernB (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro y hy
    rw [mem_Ioi] at hy
    have hnum : ContinuousAt (fun x : ℝ => 2 * min (2 * x) 1) y := by
      exact continuousAt_const.mul ((continuous_const.mul continuous_id).continuousAt.min
        continuousAt_const)
    have hden : ContinuousAt (fun x : ℝ => Real.exp (2 * Real.pi * x) - 1) y := by fun_prop
    exact (hnum.div hden (ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))))).continuousWithinAt
  set C : ℝ := max (2 / Real.pi * Real.exp 1) 4
  have hbound : IntegrableOn (fun y : ℝ => C * Real.exp (-y)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul C
  refine Integrable.mono' hbound hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [mem_Ioi] at hy
  have h2piy : 0 < 2 * Real.pi * y := by positivity
  have hsubpos : 0 < Real.exp (2 * Real.pi * y) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr h2piy)
  have hmin0 : 0 ≤ min (2 * y) 1 := le_min (by linarith) zero_le_one
  dsimp only [kernB]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) hsubpos.le)]
  rcases le_or_gt y 1 with hy1 | hy1
  · have hexp_ge : 2 * Real.pi * y ≤ Real.exp (2 * Real.pi * y) - 1 := by
      linarith [Real.add_one_le_exp (2 * Real.pi * y)]
    have hmin_le : 2 * min (2 * y) 1 ≤ 2 * (2 * y) := by gcongr; exact min_le_left _ _
    have h1 : kernB y ≤ 2 / Real.pi := by
      calc kernB y = 2 * min (2 * y) 1 / (Real.exp (2 * Real.pi * y) - 1) := rfl
        _ ≤ (2 * (2 * y)) / (2 * Real.pi * y) := by gcongr
        _ = 2 / Real.pi := by
            have hyne : y ≠ 0 := hy.ne'
            have hpne : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [hyne, hpne]
    have h2 : 1 ≤ Real.exp 1 * Real.exp (-y) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc kernB y ≤ 2 / Real.pi := h1
      _ = (2 / Real.pi) * 1 := (mul_one _).symm
      _ ≤ (2 / Real.pi) * (Real.exp 1 * Real.exp (-y)) := by gcongr
      _ = (2 / Real.pi * Real.exp 1) * Real.exp (-y) := by ring
      _ ≤ C * Real.exp (-y) := by gcongr; exact le_max_left _ _
  · have hinv := inv_exp_two_pi_sub_one_le hy1
    have hmin_le : 2 * min (2 * y) 1 ≤ 2 := by linarith [min_le_right (2 * y) 1]
    have hexp_le : Real.exp (-(2 * Real.pi * y)) ≤ Real.exp (-y) := by
      apply Real.exp_le_exp.mpr
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    calc kernB y = (2 * min (2 * y) 1) * (Real.exp (2 * Real.pi * y) - 1)⁻¹ := div_eq_mul_inv _ _
      _ ≤ 2 * (2 * Real.exp (-(2 * Real.pi * y))) := by gcongr
      _ = 4 * Real.exp (-(2 * Real.pi * y)) := by ring
      _ ≤ 4 * Real.exp (-y) := by gcongr
      _ ≤ C * Real.exp (-y) := by gcongr; exact le_max_right _ _

lemma integral_kernA_plus_kernB_le :
    (3 / 2 : ℝ) + ∫ y in Ioi (0 : ℝ), (kernA y + kernB y) ≤ 6 := by
  set pi_lo : ℝ := 31415 / 10000
  set α : ℝ := 283 / 1000
  have hpi : pi_lo < Real.pi := by
    have hpi0 : pi_lo = 3.1415 := by dsimp only [pi_lo]; norm_num
    rw [hpi0]; exact Real.pi_gt_d4
  have hα : 0 < α := by positivity
  have hexp_z03 : (6 : ℝ) ≤ Real.exp (2 * pi_lo * (3 / 10)) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * pi_lo * (3 / 10) by norm_num) 5
    have h6 : (6 : ℝ) ≤ ∑ i ∈ Finset.range 5, (2 * pi_lo * (3 / 10)) ^ i / (Nat.factorial i : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp only [pi_lo]
      norm_num [Nat.factorial]
    exact h6.trans hsum
  have hexp_pi_lo : (17 : ℝ) ≤ Real.exp pi_lo := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ pi_lo by norm_num) 5
    have h17 : (17 : ℝ) ≤ ∑ i ∈ Finset.range 5, pi_lo ^ i / (Nat.factorial i : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp only [pi_lo]
      norm_num [Nat.factorial]
    exact h17.trans hsum
  have hexp_2pi_lo : (289 : ℝ) ≤ Real.exp (2 * pi_lo) := by
    rw [show (2 * pi_lo : ℝ) = pi_lo + pi_lo by ring, Real.exp_add]
    nlinarith
  have hA_split1 : ∫ y in Ioi (0 : ℝ), kernA y =
      (∫ y in Ioc 0 (3 / 10), kernA y) +
      ((∫ y in Ioc (3 / 10) 1, kernA y) + ∫ y in Ioi 1, kernA y) := by
    have h_u1 : Ioc (0 : ℝ) (3 / 10) ∪ Ioi (3 / 10) = Ioi 0 := by
      rw [Set.Ioc_union_Ioi (by norm_num), min_eq_left (by norm_num)]
    have h_u2 : Ioc (3 / 10 : ℝ) 1 ∪ Ioi 1 = Ioi (3 / 10) := by
      rw [Set.Ioc_union_Ioi (by norm_num), min_eq_left (by norm_num)]
    rw [← h_u1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_kernA.mono_set Set.Ioc_subset_Ioi_self)
      (integrableOn_kernA.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
    congr 1
    rw [← h_u2, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_kernA.mono_set (Set.Ioi_subset_Ioi (by norm_num))).mono_set Set.Ioc_subset_Ioi_self)
      (integrableOn_kernA.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
  have hA1 : ∫ y in Ioc (0 : ℝ) (3 / 10), kernA y ≤ (3 / 10) * (6 / pi_lo) := by
    have hc_int : IntegrableOn (fun _ : ℝ => (6 / pi_lo : ℝ)) (Ioc (0 : ℝ) (3 / 10)) :=
      integrableOn_const (by simp)
    have hmono : ∫ y in Ioc (0 : ℝ) (3 / 10), kernA y ≤
        ∫ _ in Ioc (0 : ℝ) (3 / 10), (6 / pi_lo : ℝ) := by
      refine setIntegral_mono_on (integrableOn_kernA.mono_set Set.Ioc_subset_Ioi_self)
        hc_int measurableSet_Ioc fun y hy => ?_
      have hy0 : 0 < y := hy.1
      have hsubpos : 0 < Real.exp (2 * Real.pi * y) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
      have h1 : kernA y ≤ 6 / Real.pi :=
        (div_le_iff₀ hsubpos).mpr (two_sinh_le_six_div_pi_mul_exp hy0.le)
      have h2 : 6 / Real.pi ≤ 6 / pi_lo := by gcongr
      exact h1.trans h2
    have heval : ∫ _ in Ioc (0 : ℝ) (3 / 10), (6 / pi_lo : ℝ) = (3 / 10) * (6 / pi_lo) := by
      rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const,
        smul_eq_mul]; ring
    linarith
  have hA2 : ∫ y in Ioc (3 / 10 : ℝ) 1, kernA y ≤
      (7 / 10) * ((6 / 5) / (1 + α * (3 / 10))) := by
    set C₂ : ℝ := (6 / 5) / (1 + α * (3 / 10))
    have hc_int : IntegrableOn (fun _ : ℝ => C₂) (Ioc (3 / 10 : ℝ) 1) :=
      integrableOn_const (by simp)
    have hmono : ∫ y in Ioc (3 / 10 : ℝ) 1, kernA y ≤ ∫ _ in Ioc (3 / 10 : ℝ) 1, C₂ := by
      refine setIntegral_mono_on
        (integrableOn_kernA.mono_set fun y hy => by rw [mem_Ioc] at hy; rw [mem_Ioi]; linarith)
        hc_int measurableSet_Ioc fun y hy => ?_
      have hy03 : 3 / 10 ≤ y := hy.1.le
      have hypos : 0 < y := by linarith
      have hexp_ge6 : (6 : ℝ) ≤ Real.exp (2 * pi_lo * y) :=
        hexp_z03.trans (Real.exp_le_exp.mpr (by nlinarith))
      have hexp_pi_mono : Real.exp (2 * pi_lo * y) ≤ Real.exp (2 * Real.pi * y) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h_inv6 : (1 : ℝ) ≤ (1 / 6 : ℝ) * Real.exp (2 * pi_lo * y) := by
        calc (1 : ℝ) = (1 / 6 : ℝ) * 6 := by norm_num
          _ ≤ (1 / 6 : ℝ) * Real.exp (2 * pi_lo * y) := by gcongr
      have h_den_ge : (5 / 6 : ℝ) * Real.exp (2 * pi_lo * y) ≤ Real.exp (2 * Real.pi * y) - 1 := by
        calc (5 / 6 : ℝ) * Real.exp (2 * pi_lo * y)
            = Real.exp (2 * pi_lo * y) - (1 / 6 : ℝ) * Real.exp (2 * pi_lo * y) := by ring
          _ ≤ Real.exp (2 * pi_lo * y) - 1 := by linarith [h_inv6]
          _ ≤ Real.exp (2 * Real.pi * y) - 1 := by linarith [hexp_pi_mono]
      have h_pos_den : 0 < (5 / 6 : ℝ) * Real.exp (2 * pi_lo * y) := by positivity
      have h2s : 2 * Real.sinh (6 * y) ≤ Real.exp (6 * y) := by
        rw [Real.sinh_eq]; linarith [Real.exp_pos (-(6 * y))]
      have h_a_ge : 1 + α * (3 / 10) ≤ Real.exp (α * y) := by
        calc 1 + α * (3 / 10) ≤ Real.exp (α * (3 / 10)) := by linarith [Real.add_one_le_exp (α * (3 / 10))]
          _ ≤ Real.exp (α * y) := Real.exp_le_exp.mpr (by gcongr)
      have h_exp_sub : Real.exp (6 * y) / Real.exp (2 * pi_lo * y) = (Real.exp (α * y))⁻¹ := by
        rw [← Real.exp_sub, ← Real.exp_neg]
        congr 1; dsimp only [α, pi_lo]; ring
      calc kernA y = 2 * Real.sinh (6 * y) / (Real.exp (2 * Real.pi * y) - 1) := rfl
        _ ≤ Real.exp (6 * y) / ((5 / 6 : ℝ) * Real.exp (2 * pi_lo * y)) := by gcongr
        _ = (6 / 5) * (Real.exp (6 * y) / Real.exp (2 * pi_lo * y)) := by ring
        _ = (6 / 5) * (Real.exp (α * y))⁻¹ := by rw [h_exp_sub]
        _ ≤ (6 / 5) * (1 + α * (3 / 10))⁻¹ := by gcongr
        _ = C₂ := div_eq_mul_inv _ _
    have heval : ∫ _ in Ioc (3 / 10 : ℝ) 1, C₂ = (7 / 10) * C₂ := by
      rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const,
        smul_eq_mul]; ring
    linarith
  have hA3 : ∫ y in Ioi (1 : ℝ), kernA y ≤ (289 / 288) / ((1 + α) * α) := by
    have h_int_exp : IntegrableOn (fun y : ℝ => (289 / 288 : ℝ) * Real.exp (-α * y)) (Ioi 1) :=
      (integrableOn_exp_neg_mul_Ioi hα).const_mul _
    have hmono : ∫ y in Ioi (1 : ℝ), kernA y ≤
        ∫ y in Ioi (1 : ℝ), (289 / 288 : ℝ) * Real.exp (-α * y) := by
      refine setIntegral_mono_on
        (integrableOn_kernA.mono_set (Set.Ioi_subset_Ioi (by norm_num)))
        h_int_exp measurableSet_Ioi fun y hy => ?_
      rw [mem_Ioi] at hy
      have hexp_ge289 : (289 : ℝ) ≤ Real.exp (2 * pi_lo * y) :=
        hexp_2pi_lo.trans (Real.exp_le_exp.mpr (by nlinarith [show 0 < pi_lo by positivity]))
      have hexp_pi_mono : Real.exp (2 * pi_lo * y) ≤ Real.exp (2 * Real.pi * y) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h_inv289 : (1 : ℝ) ≤ (1 / 289 : ℝ) * Real.exp (2 * pi_lo * y) := by
        calc (1 : ℝ) = (1 / 289 : ℝ) * 289 := by norm_num
          _ ≤ (1 / 289 : ℝ) * Real.exp (2 * pi_lo * y) := by gcongr
      have h_den_ge : (288 / 289 : ℝ) * Real.exp (2 * pi_lo * y) ≤ Real.exp (2 * Real.pi * y) - 1 := by
        calc (288 / 289 : ℝ) * Real.exp (2 * pi_lo * y)
            = Real.exp (2 * pi_lo * y) - (1 / 289 : ℝ) * Real.exp (2 * pi_lo * y) := by ring
          _ ≤ Real.exp (2 * pi_lo * y) - 1 := by linarith [h_inv289]
          _ ≤ Real.exp (2 * Real.pi * y) - 1 := by linarith [hexp_pi_mono]
      have h_pos_den : 0 < (288 / 289 : ℝ) * Real.exp (2 * pi_lo * y) := by positivity
      have h2s : 2 * Real.sinh (6 * y) ≤ Real.exp (6 * y) := by
        rw [Real.sinh_eq]; linarith [Real.exp_pos (-(6 * y))]
      have h_exp_sub : Real.exp (6 * y) / Real.exp (2 * pi_lo * y) = Real.exp (-α * y) := by
        rw [← Real.exp_sub]; congr 1; dsimp only [α, pi_lo]; ring
      calc kernA y = 2 * Real.sinh (6 * y) / (Real.exp (2 * Real.pi * y) - 1) := rfl
        _ ≤ Real.exp (6 * y) / ((288 / 289 : ℝ) * Real.exp (2 * pi_lo * y)) := by gcongr
        _ = (289 / 288) * (Real.exp (6 * y) / Real.exp (2 * pi_lo * y)) := by ring
        _ = (289 / 288) * Real.exp (-α * y) := by rw [h_exp_sub]
    have heval : ∫ y in Ioi (1 : ℝ), (289 / 288 : ℝ) * Real.exp (-α * y) =
        (289 / 288) * (Real.exp (-α * 1) / α) := by
      rw [integral_const_mul, integral_exp_neg_mul_Ioi hα]
    have hexp_a1 : Real.exp (-α * 1) ≤ (1 + α)⁻¹ := by
      rw [mul_one, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp α])
    calc ∫ y in Ioi (1 : ℝ), kernA y ≤ (289 / 288) * (Real.exp (-α * 1) / α) := by linarith
      _ ≤ (289 / 288) * ((1 + α)⁻¹ / α) := by gcongr
      _ = (289 / 288) / ((1 + α) * α) := by field_simp
  have hB_split : ∫ y in Ioi (0 : ℝ), kernB y =
      (∫ y in Ioc 0 (1 / 2), kernB y) + ∫ y in Ioi (1 / 2), kernB y := by
    have h_u : Ioc (0 : ℝ) (1 / 2) ∪ Ioi (1 / 2) = Ioi 0 := by
      rw [Set.Ioc_union_Ioi (by norm_num), min_eq_left (by norm_num)]
    rw [← h_u, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_kernB.mono_set Set.Ioc_subset_Ioi_self)
      (integrableOn_kernB.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
  have hB1 : ∫ y in Ioc (0 : ℝ) (1 / 2), kernB y ≤ 1 / pi_lo := by
    have hc_int : IntegrableOn (fun _ : ℝ => (2 / pi_lo : ℝ)) (Ioc (0 : ℝ) (1 / 2)) :=
      integrableOn_const (by simp)
    have hmono : ∫ y in Ioc (0 : ℝ) (1 / 2), kernB y ≤
        ∫ _ in Ioc (0 : ℝ) (1 / 2), (2 / pi_lo : ℝ) := by
      refine setIntegral_mono_on (integrableOn_kernB.mono_set Set.Ioc_subset_Ioi_self)
        hc_int measurableSet_Ioc fun y hy => ?_
      have hy0 : 0 < y := hy.1
      have h2piy : 0 < 2 * pi_lo * y := by norm_num [pi_lo]; positivity
      have hexp_ge : 2 * pi_lo * y ≤ Real.exp (2 * Real.pi * y) - 1 := by
        have h1 : 2 * pi_lo * y ≤ 2 * Real.pi * y := by gcongr
        linarith [Real.add_one_le_exp (2 * Real.pi * y)]
      have hmin_le : 2 * min (2 * y) 1 ≤ 2 * (2 * y) := by gcongr; exact min_le_left _ _
      calc kernB y = 2 * min (2 * y) 1 / (Real.exp (2 * Real.pi * y) - 1) := rfl
        _ ≤ (2 * (2 * y)) / (2 * pi_lo * y) := by gcongr
        _ = 2 / pi_lo := by
            have hyne : y ≠ 0 := hy0.ne'
            have hpne : pi_lo ≠ 0 := by norm_num [pi_lo]
            field_simp [hyne, hpne]
    have heval : ∫ _ in Ioc (0 : ℝ) (1 / 2), (2 / pi_lo : ℝ) = 1 / pi_lo := by
      rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const,
        smul_eq_mul]; ring
    linarith
  have hB2 : ∫ y in Ioi (1 / 2 : ℝ), kernB y ≤
      2 * (17 / 16) / (17 * (2 * pi_lo)) := by
    have h2pi_pos : 0 < 2 * pi_lo := by norm_num [pi_lo]
    have h_int_exp : IntegrableOn
        (fun y : ℝ => (2 * (17 / 16) : ℝ) * Real.exp (-(2 * pi_lo) * y)) (Ioi (1 / 2)) :=
      (integrableOn_exp_neg_mul_Ioi h2pi_pos).const_mul _
    have hmono : ∫ y in Ioi (1 / 2 : ℝ), kernB y ≤
        ∫ y in Ioi (1 / 2 : ℝ), (2 * (17 / 16) : ℝ) * Real.exp (-(2 * pi_lo) * y) := by
      refine setIntegral_mono_on
        (integrableOn_kernB.mono_set (Set.Ioi_subset_Ioi (by norm_num)))
        h_int_exp measurableSet_Ioi fun y hy => ?_
      rw [mem_Ioi] at hy
      have hexp_ge17 : (17 : ℝ) ≤ Real.exp (2 * pi_lo * y) :=
        hexp_pi_lo.trans (Real.exp_le_exp.mpr (by nlinarith [show 0 < pi_lo by positivity]))
      have hexp_pi_mono : Real.exp (2 * pi_lo * y) ≤ Real.exp (2 * Real.pi * y) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h_inv17 : (1 : ℝ) ≤ (1 / 17 : ℝ) * Real.exp (2 * pi_lo * y) := by
        calc (1 : ℝ) = (1 / 17 : ℝ) * 17 := by norm_num
          _ ≤ (1 / 17 : ℝ) * Real.exp (2 * pi_lo * y) := by gcongr
      have h_den_ge : (16 / 17 : ℝ) * Real.exp (2 * pi_lo * y) ≤ Real.exp (2 * Real.pi * y) - 1 := by
        calc (16 / 17 : ℝ) * Real.exp (2 * pi_lo * y)
            = Real.exp (2 * pi_lo * y) - (1 / 17 : ℝ) * Real.exp (2 * pi_lo * y) := by ring
          _ ≤ Real.exp (2 * pi_lo * y) - 1 := by linarith [h_inv17]
          _ ≤ Real.exp (2 * Real.pi * y) - 1 := by linarith [hexp_pi_mono]
      have h_pos_den : 0 < (16 / 17 : ℝ) * Real.exp (2 * pi_lo * y) := by positivity
      have hmin_le : 2 * min (2 * y) 1 ≤ 2 := by linarith [min_le_right (2 * y) 1]
      calc kernB y = 2 * min (2 * y) 1 / (Real.exp (2 * Real.pi * y) - 1) := rfl
        _ ≤ 2 / ((16 / 17 : ℝ) * Real.exp (2 * pi_lo * y)) := by gcongr
        _ = (2 * (17 / 16)) * Real.exp (-(2 * pi_lo) * y) := by
            rw [neg_mul, Real.exp_neg]; field_simp
    have heval : ∫ y in Ioi (1 / 2 : ℝ), (2 * (17 / 16) : ℝ) * Real.exp (-(2 * pi_lo) * y) =
        2 * (17 / 16) * (Real.exp (-(2 * pi_lo) * (1 / 2)) / (2 * pi_lo)) := by
      rw [integral_const_mul, integral_exp_neg_mul_Ioi h2pi_pos]
    have hexp_half : Real.exp (-(2 * pi_lo) * (1 / 2)) ≤ (17 : ℝ)⁻¹ := by
      rw [show -(2 * pi_lo) * (1 / 2) = -pi_lo by ring, Real.exp_neg]
      exact inv_anti₀ (by norm_num) hexp_pi_lo
    calc ∫ y in Ioi (1 / 2 : ℝ), kernB y
        ≤ 2 * (17 / 16) * (Real.exp (-(2 * pi_lo) * (1 / 2)) / (2 * pi_lo)) := by linarith
      _ ≤ 2 * (17 / 16) * ((17 : ℝ)⁻¹ / (2 * pi_lo)) := by gcongr
      _ = 2 * (17 / 16) / (17 * (2 * pi_lo)) := by field_simp
  rw [integral_add integrableOn_kernA integrableOn_kernB, hA_split1, hB_split]
  have hnum : (3 / 2 : ℝ) + ((3 / 10) * (6 / pi_lo) +
      ((7 / 10) * ((6 / 5) / (1 + α * (3 / 10))) + (289 / 288) / ((1 + α) * α))) +
      (1 / pi_lo + 2 * (17 / 16) / (17 * (2 * pi_lo))) ≤ 6 := by
    dsimp only [pi_lo, α]
    norm_num
  linarith

theorem main_proof :
    ∀ (x : ℝ), 1 ≤ x → ∀ s : ℂ, s ≠ 1 → 0 ≤ s.re → |s.im| ≤ 6 * x →
      ‖riemannZeta s -
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℂ) ^ (-s)) -
          (x : ℂ) ^ (1 - s) / (s - 1)‖ ≤
        6 * x ^ (-s.re) := by
  intro x hx s hs hsre0 hsim
  by_cases hcase : 2 * ((⌊x⌋₊ : ℝ) + 1) ≤ s.re
  · exact norm_zeta_sub_prefix_le_of_two_mul_le hx hcase
  · push Not at hcase
    set N : ℕ := ⌊x⌋₊
    set M : ℝ := (N : ℝ) + 1
    have hMx : x < M := Nat.lt_floor_add_one x
    have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hM1 : 1 ≤ M := by linarith
    have hMpos : 0 < M := by linarith
    have hap := abel_plana_eq (N := N) hs
    dsimp only [apRHS] at hap
    have hdiff : riemannZeta s - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) - (x : ℂ) ^ (1 - s) / (s - 1) =
        (((M : ℂ) ^ (1 - s) - (x : ℂ) ^ (1 - s)) / (s - 1)) + ((M : ℂ) ^ (-s) / 2) +
          2 * ∫ y in Ioi (0 : ℝ), apIntegrand M s y := by
      rw [hap]
      ring
    rw [hdiff]
    have h_bd1 := norm_bridge_div_le hx hs hsre0
    have h_bd2 : ‖(M : ℂ) ^ (-s) / 2‖ ≤ (1 / 2 : ℝ) * x ^ (-s.re) := by
      rw [norm_div, Complex.norm_ofNat, norm_cpow_neg_of_pos hMpos s]
      have hMx_pow : M ^ (-s.re) ≤ x ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos hxp hMx.le (by linarith)
      linarith
    have hsimM : |s.im| ≤ 6 * M := le_trans hsim (by linarith)
    have h_bd3 : ‖2 * ∫ y in Ioi (0 : ℝ), apIntegrand M s y‖ ≤
        x ^ (-s.re) * ∫ y in Ioi (0 : ℝ), (kernA y + kernB y) := by
      have hnorm2 : ‖2 * ∫ y in Ioi (0 : ℝ), apIntegrand M s y‖ =
          2 * ‖∫ y in Ioi (0 : ℝ), apIntegrand M s y‖ := by
        rw [Complex.norm_mul, Complex.norm_ofNat]
      have h_int_abs := norm_integral_le_integral_norm (f := apIntegrand M s)
        (μ := volume.restrict (Ioi 0))
      have h_norm_int : IntegrableOn (fun y : ℝ => ‖apIntegrand M s y‖) (Ioi 0) :=
        (integrableOn_apIntegrand hM1 s).norm
      have h_kern_int : IntegrableOn (fun y : ℝ => x ^ (-s.re) * (kernA y + kernB y)) (Ioi 0) :=
        (integrableOn_kernA.add integrableOn_kernB).const_mul (x ^ (-s.re))
      have h_pt : ∫ y in Ioi (0 : ℝ), 2 * ‖apIntegrand M s y‖ ≤
          ∫ y in Ioi (0 : ℝ), x ^ (-s.re) * (kernA y + kernB y) := by
        refine setIntegral_mono_on (h_norm_int.const_mul 2) h_kern_int measurableSet_Ioi fun y hy => ?_
        rw [mem_Ioi] at hy
        have hsubpos : 0 < Real.exp (2 * Real.pi * y) - 1 :=
          sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
        have h_two_i : ‖(2 : ℂ) * Complex.I‖ = 2 := by
          rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
        have h_inv_norm : ‖(((Real.exp (2 * Real.pi * y) - 1)⁻¹ : ℝ) : ℂ)‖ =
            (Real.exp (2 * Real.pi * y) - 1)⁻¹ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsubpos.le)]
        have h_pt_diff := norm_zPlus_cpow_diff_le hMpos hsre0 hcase.le hsimM hy
        have hMx_pow : M ^ (-s.re) ≤ x ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos hxp hMx.le (by linarith)
        have h_ker_nonneg : 0 ≤ 2 * Real.sinh (6 * y) + 2 * min (2 * y) 1 := by
          have hsinh0 : 0 ≤ Real.sinh (6 * y) := by
            rw [Real.sinh_eq]
            have : Real.exp (-(6 * y)) ≤ Real.exp (6 * y) := Real.exp_le_exp.mpr (by linarith)
            linarith
          have hmin0 : 0 ≤ min (2 * y) 1 := le_min (by linarith) zero_le_one
          linarith
        dsimp only [apIntegrand, kernA, kernB]
        rw [Complex.norm_mul, Complex.norm_div, h_two_i, h_inv_norm]
        calc 2 * ((‖zPlus M (-y) ^ (-s) - zPlus M y ^ (-s)‖ / 2) *
              (Real.exp (2 * Real.pi * y) - 1)⁻¹)
            = ‖zPlus M (-y) ^ (-s) - zPlus M y ^ (-s)‖ / (Real.exp (2 * Real.pi * y) - 1) := by
              ring
          _ ≤ (M ^ (-s.re) * (2 * Real.sinh (6 * y) + 2 * min (2 * y) 1)) /
              (Real.exp (2 * Real.pi * y) - 1) := by gcongr
          _ ≤ (x ^ (-s.re) * (2 * Real.sinh (6 * y) + 2 * min (2 * y) 1)) /
              (Real.exp (2 * Real.pi * y) - 1) := by gcongr
          _ = x ^ (-s.re) *
              (2 * Real.sinh (6 * y) / (Real.exp (2 * Real.pi * y) - 1) +
                2 * min (2 * y) 1 / (Real.exp (2 * Real.pi * y) - 1)) := by ring
      calc ‖2 * ∫ y in Ioi (0 : ℝ), apIntegrand M s y‖
          = 2 * ‖∫ y in Ioi (0 : ℝ), apIntegrand M s y‖ := hnorm2
        _ ≤ 2 * ∫ y in Ioi (0 : ℝ), ‖apIntegrand M s y‖ := by gcongr
        _ = ∫ y in Ioi (0 : ℝ), 2 * ‖apIntegrand M s y‖ := (integral_const_mul _ _).symm
        _ ≤ ∫ y in Ioi (0 : ℝ), x ^ (-s.re) * (kernA y + kernB y) := h_pt
        _ = x ^ (-s.re) * ∫ y in Ioi (0 : ℝ), (kernA y + kernB y) := integral_const_mul _ _
    have hx_pow_nonneg : 0 ≤ x ^ (-s.re) := Real.rpow_nonneg hxp.le _
    calc ‖(((M : ℂ) ^ (1 - s) - (x : ℂ) ^ (1 - s)) / (s - 1)) + ((M : ℂ) ^ (-s) / 2) +
          2 * ∫ y in Ioi (0 : ℝ), apIntegrand M s y‖
        ≤ ‖(((M : ℂ) ^ (1 - s) - (x : ℂ) ^ (1 - s)) / (s - 1)) + ((M : ℂ) ^ (-s) / 2)‖ +
            ‖2 * ∫ y in Ioi (0 : ℝ), apIntegrand M s y‖ := norm_add_le _ _
      _ ≤ (‖((M : ℂ) ^ (1 - s) - (x : ℂ) ^ (1 - s)) / (s - 1)‖ + ‖(M : ℂ) ^ (-s) / 2‖) +
            ‖2 * ∫ y in Ioi (0 : ℝ), apIntegrand M s y‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ (x ^ (-s.re) + (1 / 2 : ℝ) * x ^ (-s.re)) +
            x ^ (-s.re) * ∫ y in Ioi (0 : ℝ), (kernA y + kernB y) := by gcongr
      _ = x ^ (-s.re) * ((3 / 2 : ℝ) + ∫ y in Ioi (0 : ℝ), (kernA y + kernB y)) := by ring
      _ ≤ x ^ (-s.re) * 6 := mul_le_mul_of_nonneg_left integral_kernA_plus_kernB_le hx_pow_nonneg
      _ = 6 * x ^ (-s.re) := by ring

end MO419384

theorem OMA.solution : type_of% @OMA.S_mo_419384.main := MO419384.main_proof
