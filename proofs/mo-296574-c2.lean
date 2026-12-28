import OMAStatements.S_mo_296574_c2

namespace OMA.P_mo_296574_c2

open MeasureTheory Set Filter
open scoped Topology ENNReal Real

private def uhp : Set ℂ := {z : ℂ | 0 < z.im}

private lemma closedBall_subset_uhp {z : ℂ} {δ : ℝ} (hδ : δ < z.im) :
    Metric.closedBall z δ ⊆ uhp := by
  intro w hw
  have h1 : |w.im - z.im| ≤ ‖w - z‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
  have h2 : ‖w - z‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
  have h3 : z.im - w.im ≤ δ := by linarith [(abs_le.mp (h1.trans h2)).1]
  show 0 < w.im
  linarith

private lemma closedBall_subset_rect {x₁ x₂ y₁ y₂ δ : ℝ} {z : ℂ}
    (hz : z ∈ Icc x₁ x₂ ×ℂ Icc y₁ y₂) :
    Metric.closedBall z δ ⊆ Icc (x₁ - δ) (x₂ + δ) ×ℂ Icc (y₁ - δ) (y₂ + δ) := by
  intro w hw
  have hdist : ‖w - z‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
  have hre : |w.re - z.re| ≤ δ := by
    have h := Complex.abs_re_le_norm (w - z)
    rw [Complex.sub_re] at h
    exact h.trans hdist
  have him : |w.im - z.im| ≤ δ := by
    have h := Complex.abs_im_le_norm (w - z)
    rw [Complex.sub_im] at h
    exact h.trans hdist
  rw [abs_le] at hre him
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
    ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

private lemma rect_subset_uhp {x₁ x₂ y₁ y₂ : ℝ} (hy₁ : 0 < y₁) :
    Icc x₁ x₂ ×ℂ Icc y₁ y₂ ⊆ uhp :=
  fun _ hz => lt_of_lt_of_le hy₁ hz.2.1

private lemma circleMap_eq_add_polarCoord_symm (z : ℂ) (r θ : ℝ) :
    circleMap z r θ = z + Complex.polarCoord.symm (r, θ) := by
  simp [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]

private lemma volume_rect_lt_top (x₁ x₂ y₁ y₂ : ℝ) :
    volume (Icc x₁ x₂ ×ℂ Icc y₁ y₂) < ∞ := by
  have hpre : Icc x₁ x₂ ×ℂ Icc y₁ y₂ =
      Complex.measurableEquivRealProd ⁻¹' (Icc x₁ x₂ ×ˢ Icc y₁ y₂) := by
    ext z; rfl
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top

private lemma enorm_le_area_l1 {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g uhp)
    {z : ℂ} {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < z.im) :
    ENNReal.ofReal (π * δ ^ 2) * ‖g z‖ₑ ≤ ∫⁻ w in Metric.closedBall z δ, ‖g w‖ₑ := by
  have hsub : Metric.closedBall z δ ⊆ uhp := closedBall_subset_uhp hδ
  have hcont_ball : ContinuousOn g (Metric.closedBall z δ) := hg.continuousOn.mono hsub
  have hrad : ∀ r ∈ Ioo (0 : ℝ) δ,
      ENNReal.ofReal (2 * π * r) * ‖g z‖ₑ ≤
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * ‖g (z + Complex.polarCoord.symm (r, θ))‖ₑ := by
    intro r hr
    have hcl : closure (Metric.ball z |r|) ⊆ Metric.closedBall z δ := by
      rw [abs_of_pos hr.1]
      exact (Metric.closure_ball_subset_closedBall).trans (Metric.closedBall_subset_closedBall hr.2.le)
    have hdiff : DiffContOnCl ℂ g (Metric.ball z |r|) :=
      ⟨hg.mono ((subset_closure.trans hcl).trans hsub),
        hg.continuousOn.mono (hcl.trans hsub)⟩
    have havg : g z = (2 * π)⁻¹ • ∫ θ in Ioo (-π) π, g (z + Complex.polarCoord.symm (r, θ)) := by
      calc g z = Real.circleAverage g z r := hdiff.circleAverage.symm
        _ = (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, g (circleMap z r (θ + (-π))) :=
            Real.circleAverage_eq_integral_add (-π)
        _ = (2 * π)⁻¹ • ∫ θ in (-π : ℝ)..π, g (circleMap z r θ) := by
            rw [intervalIntegral.integral_comp_add_right (fun θ => g (circleMap z r θ))]
            congr 2 <;> ring
        _ = (2 * π)⁻¹ • ∫ θ in Ioc (-π) π, g (circleMap z r θ) := by
            rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        _ = (2 * π)⁻¹ • ∫ θ in Ioo (-π) π, g (circleMap z r θ) := by
            congr 1; exact setIntegral_congr_set Ioo_ae_eq_Ioc.symm
        _ = (2 * π)⁻¹ • ∫ θ in Ioo (-π) π, g (z + Complex.polarCoord.symm (r, θ)) := by
            simp_rw [circleMap_eq_add_polarCoord_symm]
    have hnorm : ‖g z‖ₑ ≤
        ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ θ in Ioo (-π) π, ‖g (z + Complex.polarCoord.symm (r, θ))‖ₑ := by
      calc ‖g z‖ₑ
          = ‖(2 * π)⁻¹ • ∫ θ in Ioo (-π) π, g (z + Complex.polarCoord.symm (r, θ))‖ₑ := by
              rw [havg]
        _ = ‖(2 * π)⁻¹‖ₑ * ‖∫ θ in Ioo (-π) π, g (z + Complex.polarCoord.symm (r, θ))‖ₑ :=
              enorm_smul _ _
        _ ≤ ENNReal.ofReal (2 * π)⁻¹ *
              ∫⁻ θ in Ioo (-π) π, ‖g (z + Complex.polarCoord.symm (r, θ))‖ₑ := by
              gcongr
              · rw [Real.enorm_of_nonneg (by positivity)]
              · exact enorm_integral_le_lintegral_enorm _
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    calc ENNReal.ofReal (2 * π * r) * ‖g z‖ₑ
        = ENNReal.ofReal r * (ENNReal.ofReal (2 * π) * ‖g z‖ₑ) := by
            rw [ENNReal.ofReal_mul h2pi_pos.le]; ring
      _ ≤ ENNReal.ofReal r *
            (ENNReal.ofReal (2 * π) *
              (ENNReal.ofReal (2 * π)⁻¹ *
                ∫⁻ θ in Ioo (-π) π, ‖g (z + Complex.polarCoord.symm (r, θ))‖ₑ)) := by
            gcongr
      _ = ENNReal.ofReal r *
            ∫⁻ θ in Ioo (-π) π, ‖g (z + Complex.polarCoord.symm (r, θ))‖ₑ := by
            rw [← mul_assoc (ENNReal.ofReal (2 * π)), ← ENNReal.ofReal_mul h2pi_pos.le,
              mul_inv_cancel₀ h2pi_pos.ne', ENNReal.ofReal_one, one_mul]
      _ = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * ‖g (z + Complex.polarCoord.symm (r, θ))‖ₑ := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmaps : MapsTo (fun p : ℝ × ℝ => z + Complex.polarCoord.symm p)
      (Ioo 0 δ ×ˢ Ioo (-π) π) (Metric.closedBall z δ) := by
    intro p hp
    simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
    exact hp.1.2.le
  have hmeas_comp : AEMeasurable
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * ‖g (z + Complex.polarCoord.symm p)‖ₑ)
      ((volume.restrict (Ioo 0 δ)).prod (volume.restrict (Ioo (-π) π))) := by
    have hpc : Continuous (fun p : ℝ × ℝ => z + Complex.polarCoord.symm p) := by
      simp_rw [Complex.polarCoord_symm_apply]; fun_prop
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((ENNReal.continuous_ofReal.comp continuous_fst).continuousOn.aemeasurable
      (measurableSet_Ioo.prod measurableSet_Ioo)).mul
      ((hcont_ball.comp hpc.continuousOn hmaps).enorm.aemeasurable
        (measurableSet_Ioo.prod measurableSet_Ioo))
  have hlint_r : ∫⁻ r in Ioo (0 : ℝ) δ, ENNReal.ofReal (2 * π * r) =
      ENNReal.ofReal (π * δ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [MeasureTheory.integral_Ioc_eq_integral_Ioo.symm,
        ← intervalIntegral.integral_of_le hδ0.le]
      congr 1
      have : (fun r : ℝ => 2 * π * r) = fun r => (2 * π) * r := rfl
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    · exact ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact mul_nonneg (by positivity) hr.1.le
  calc ENNReal.ofReal (π * δ ^ 2) * ‖g z‖ₑ
      = (∫⁻ r in Ioo (0 : ℝ) δ, ENNReal.ofReal (2 * π * r)) * ‖g z‖ₑ := by rw [hlint_r]
    _ = ∫⁻ r in Ioo (0 : ℝ) δ, ENNReal.ofReal (2 * π * r) * ‖g z‖ₑ := by
          rw [← lintegral_mul_const'' _ (by fun_prop)]
    _ ≤ ∫⁻ r in Ioo (0 : ℝ) δ,
          ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * ‖g (z + Complex.polarCoord.symm (r, θ))‖ₑ :=
          setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hrad)
    _ = ∫⁻ p in Ioo 0 δ ×ˢ Ioo (-π) π,
          ENNReal.ofReal p.1 * ‖g (z + Complex.polarCoord.symm p)‖ₑ := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas_comp]
    _ = ∫⁻ p in Ioo 0 δ ×ˢ Ioo (-π) π,
          ENNReal.ofReal p.1 •
            (Metric.closedBall z δ).indicator (fun w => ‖g w‖ₑ)
              (z + Complex.polarCoord.symm p) := by
          refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
          rw [Set.indicator_of_mem (hmaps hp), smul_eq_mul]
    _ ≤ ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 •
            (Metric.closedBall z δ).indicator (fun w => ‖g w‖ₑ)
              (z + Complex.polarCoord.symm p) := by
          refine lintegral_mono_set ?_
          intro p hp
          exact ⟨hp.1.1, hp.2⟩
    _ = ∫⁻ w : ℂ, (Metric.closedBall z δ).indicator (fun w => ‖g w‖ₑ) (z + w) :=
          Complex.lintegral_comp_polarCoord_symm
            (fun w => (Metric.closedBall z δ).indicator (fun w => ‖g w‖ₑ) (z + w))
    _ = ∫⁻ w : ℂ, (Metric.closedBall z δ).indicator (fun w => ‖g w‖ₑ) w :=
          lintegral_add_left_eq_self _ z
    _ = ∫⁻ w in Metric.closedBall z δ, ‖g w‖ₑ :=
          lintegral_indicator measurableSet_closedBall _

private lemma enorm_le_areaNorm_one {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g uhp)
    {x₁ x₂ y₁ y₂ : ℝ} (hy₁ : 0 < y₁) {z : ℂ} (hz : z ∈ Icc x₁ x₂ ×ℂ Icc y₁ y₂) :
    ‖g z‖ₑ ≤ (ENNReal.ofReal (π * (y₁ / 2) ^ 2))⁻¹ *
      OMA.S_mo_296574_c2.areaNorm 1 g (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ / 2) (y₂ + y₁ / 2) := by
  have hδ0 : 0 < y₁ / 2 := by linarith
  have hδ : y₁ / 2 < z.im := by linarith [hz.2.1]
  have hpi_pos : (0 : ℝ) < π * (y₁ / 2) ^ 2 := by positivity
  have h1 : ENNReal.ofReal (π * (y₁ / 2) ^ 2) * ‖g z‖ₑ ≤
      OMA.S_mo_296574_c2.areaNorm 1 g (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ / 2) (y₂ + y₁ / 2) := by
    calc ENNReal.ofReal (π * (y₁ / 2) ^ 2) * ‖g z‖ₑ
        ≤ ∫⁻ w in Metric.closedBall z (y₁ / 2), ‖g w‖ₑ := enorm_le_area_l1 hg hδ0 hδ
      _ ≤ ∫⁻ w in Icc (x₁ - y₁ / 2) (x₂ + y₁ / 2) ×ℂ Icc (y₁ / 2) (y₂ + y₁ / 2), ‖g w‖ₑ := by
            have := closedBall_subset_rect (δ := y₁ / 2) hz
            have heq : y₁ - y₁ / 2 = y₁ / 2 := by ring
            rw [heq] at this
            exact lintegral_mono_set this
      _ = OMA.S_mo_296574_c2.areaNorm 1 g (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ / 2) (y₂ + y₁ / 2) := by
            rw [OMA.S_mo_296574_c2.areaNorm, eLpNorm_one_eq_lintegral_enorm]
  have hne0 : ENNReal.ofReal (π * (y₁ / 2) ^ 2) ≠ 0 := ENNReal.ofReal_pos.mpr hpi_pos |>.ne'
  have hnetop : ENNReal.ofReal (π * (y₁ / 2) ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
  calc ‖g z‖ₑ
      = (ENNReal.ofReal (π * (y₁ / 2) ^ 2))⁻¹ * (ENNReal.ofReal (π * (y₁ / 2) ^ 2) * ‖g z‖ₑ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    _ ≤ (ENNReal.ofReal (π * (y₁ / 2) ^ 2))⁻¹ *
          OMA.S_mo_296574_c2.areaNorm 1 g (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ / 2) (y₂ + y₁ / 2) := by
          gcongr

private lemma areaNorm_le_of_bound {q : ℝ≥0∞} {g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ} {C : ℝ≥0∞}
    (hb : ∀ z ∈ Icc x₁ x₂ ×ℂ Icc y₁ y₂, ‖g z‖ₑ ≤ C) :
    OMA.S_mo_296574_c2.areaNorm q g x₁ x₂ y₁ y₂ ≤
      C * volume (Icc x₁ x₂ ×ℂ Icc y₁ y₂) ^ q.toReal⁻¹ := by
  have hae : ∀ᵐ z ∂volume.restrict (Icc x₁ x₂ ×ℂ Icc y₁ y₂), ‖g z‖ₑ ≤ C :=
    (ae_restrict_mem (isClosed_Icc.reProdIm isClosed_Icc).measurableSet).mono hb
  simpa [OMA.S_mo_296574_c2.areaNorm, Measure.restrict_apply_univ] using
    eLpNorm_le_of_ae_enorm_bound hae

private lemma hardyNorm_le_of_bound {q : ℝ≥0∞} {g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ} {C : ℝ≥0∞}
    (hb : ∀ z ∈ Icc x₁ x₂ ×ℂ Icc y₁ y₂, ‖g z‖ₑ ≤ C) :
    OMA.S_mo_296574_c2.hardyNorm q g x₁ x₂ y₁ y₂ ≤
      C * volume (Icc x₁ x₂) ^ q.toReal⁻¹ := by
  refine iSup₂_le fun y hy => ?_
  have hae : ∀ᵐ x : ℝ ∂volume.restrict (Icc x₁ x₂), ‖g ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ ≤ C :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hx => hb _ ⟨by simpa using hx, by simpa using hy⟩
  simpa [Measure.restrict_apply_univ] using eLpNorm_le_of_ae_enorm_bound hae

private lemma areaNorm_one_le_areaNorm {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g uhp) {x₁ x₂ y₁ y₂ : ℝ} (hy₁ : 0 < y₁) :
    OMA.S_mo_296574_c2.areaNorm 1 g x₁ x₂ y₁ y₂ ≤
      OMA.S_mo_296574_c2.areaNorm p g x₁ x₂ y₁ y₂ *
        volume (Icc x₁ x₂ ×ℂ Icc y₁ y₂) ^ (1 - 1 / p.toReal) := by
  have hm : AEStronglyMeasurable g (volume.restrict (Icc x₁ x₂ ×ℂ Icc y₁ y₂)) :=
    (hg.continuousOn.mono (rect_subset_uhp hy₁)).aestronglyMeasurable
      (isClosed_Icc.reProdIm isClosed_Icc).measurableSet
  simpa [OMA.S_mo_296574_c2.areaNorm, Measure.restrict_apply_univ] using
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hm

private lemma areaNorm_one_le_hardyNorm {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g uhp) {x₁ x₂ y₁ y₂ : ℝ} (hy₁ : 0 < y₁) :
    OMA.S_mo_296574_c2.areaNorm 1 g x₁ x₂ y₁ y₂ ≤
      OMA.S_mo_296574_c2.hardyNorm p g x₁ x₂ y₁ y₂ *
        volume (Icc x₁ x₂) ^ (1 - 1 / p.toReal) * volume (Icc y₁ y₂) := by
  have hcont : ContinuousOn (fun q : ℝ × ℝ => g ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
      (Icc x₁ x₂ ×ˢ Icc y₁ y₂) := by
    have hpc : Continuous (fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) := by fun_prop
    exact hg.continuousOn.comp hpc.continuousOn fun q hq => by
      show 0 < ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I).im
      simpa using lt_of_lt_of_le hy₁ hq.2.1
  have hmeas : AEMeasurable (fun q : ℝ × ℝ => ‖g ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ₑ)
      ((volume.restrict (Icc x₁ x₂)).prod (volume.restrict (Icc y₁ y₂))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hcont.enorm.aemeasurable (measurableSet_Icc.prod measurableSet_Icc)
  have hrew : OMA.S_mo_296574_c2.areaNorm 1 g x₁ x₂ y₁ y₂ =
      ∫⁻ y in Icc y₁ y₂, ∫⁻ x in Icc x₁ x₂, ‖g ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ := by
    rw [OMA.S_mo_296574_c2.areaNorm, eLpNorm_one_eq_lintegral_enorm,
      ← lintegral_indicator (isClosed_Icc.reProdIm isClosed_Icc).measurableSet,
      ← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding]
    have heq : (fun q : ℝ × ℝ =>
        (Icc x₁ x₂ ×ℂ Icc y₁ y₂).indicator (fun z => ‖g z‖ₑ)
          (Complex.measurableEquivRealProd.symm q)) =
        (Icc x₁ x₂ ×ˢ Icc y₁ y₂).indicator
          (fun q : ℝ × ℝ => ‖g ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ₑ) := by
      ext ⟨x, y⟩
      by_cases h : (x, y) ∈ Icc x₁ x₂ ×ˢ Icc y₁ y₂
      · have h' : Complex.measurableEquivRealProd.symm (x, y) ∈ Icc x₁ x₂ ×ℂ Icc y₁ y₂ := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
        exact congrArg (fun z : ℂ => ‖g z‖ₑ) (by apply Complex.ext <;> simp)
      · have h' : Complex.measurableEquivRealProd.symm (x, y) ∉ Icc x₁ x₂ ×ℂ Icc y₁ y₂ := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    rw [heq, lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc),
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ hmeas]
  calc OMA.S_mo_296574_c2.areaNorm 1 g x₁ x₂ y₁ y₂
      = ∫⁻ y in Icc y₁ y₂, ∫⁻ x in Icc x₁ x₂, ‖g ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ := hrew
    _ ≤ ∫⁻ _y in Icc y₁ y₂,
          OMA.S_mo_296574_c2.hardyNorm p g x₁ x₂ y₁ y₂ *
            volume (Icc x₁ x₂) ^ (1 - 1 / p.toReal) := by
          refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun y hy => ?_)
          have hm_x : AEStronglyMeasurable (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I))
              (volume.restrict (Icc x₁ x₂)) :=
            (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
              fun x hx => ⟨hx, hy⟩).aestronglyMeasurable measurableSet_Icc
          calc ∫⁻ x in Icc x₁ x₂, ‖g ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ
              = eLpNorm (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) 1
                  (volume.restrict (Icc x₁ x₂)) := (eLpNorm_one_eq_lintegral_enorm).symm
            _ ≤ eLpNorm (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) p
                  (volume.restrict (Icc x₁ x₂)) * volume (Icc x₁ x₂) ^ (1 - 1 / p.toReal) := by
                  simpa [Measure.restrict_apply_univ] using
                    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hm_x
            _ ≤ OMA.S_mo_296574_c2.hardyNorm p g x₁ x₂ y₁ y₂ *
                  volume (Icc x₁ x₂) ^ (1 - 1 / p.toReal) := by
                  gcongr
                  exact le_iSup₂_of_le y hy le_rfl
    _ = OMA.S_mo_296574_c2.hardyNorm p g x₁ x₂ y₁ y₂ *
          volume (Icc x₁ x₂) ^ (1 - 1 / p.toReal) * volume (Icc y₁ y₂) := by
          rw [setLIntegral_const]

private lemma tendsto_zero_of_le_mul {a b : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hle : ∀ n, a n ≤ C * b n) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hb (Or.inr hC)) (fun _ => bot_le) hle

theorem main_proof : ∀ p q : ℝ≥0∞, 1 ≤ p → 1 ≤ q →
    ∀ (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ),
      (∀ n, DifferentiableOn ℂ (F n) {z : ℂ | 0 < z.im}) →
      DifferentiableOn ℂ f {z : ℂ | 0 < z.im} →
      (OMA.S_mo_296574_c2.ConvergesLoc (OMA.S_mo_296574_c2.hardyNorm p) F f →
        OMA.S_mo_296574_c2.ConvergesLoc (OMA.S_mo_296574_c2.hardyNorm q) F f) ∧
      (OMA.S_mo_296574_c2.ConvergesLoc (OMA.S_mo_296574_c2.areaNorm p) F f →
        OMA.S_mo_296574_c2.ConvergesLoc (OMA.S_mo_296574_c2.areaNorm q) F f) := by
  intro p q hp _hq F f hF hf
  have hsub : ∀ n, DifferentiableOn ℂ (F n - f) uhp := fun n => (hF n).sub hf
  have hvol_rpow_ne_top : ∀ {μ : ℝ≥0∞} {e : ℝ}, μ < ∞ → 0 ≤ e → μ ^ e ≠ ∞ :=
    fun hμ he => (ENNReal.rpow_lt_top_of_nonneg he hμ.ne).ne
  have hexp_p : 0 ≤ 1 - 1 / p.toReal := by
    have : 1 ≤ p.toReal ∨ p = ∞ := by
      rcases eq_or_ne p ∞ with rfl | hne
      · exact Or.inr rfl
      · exact Or.inl (by simpa using ENNReal.toReal_mono hne hp)
    rcases this with h | rfl
    · have : 1 / p.toReal ≤ 1 := by rw [div_le_one (by linarith)]; exact h
      linarith
    · simp
  constructor
  · intro hconv x₁ x₂ y₁ y₂ hx hy₁ hy₂
    have hδ0 : 0 < y₁ / 2 := by linarith
    let K : ℝ≥0∞ := (ENNReal.ofReal (π * (y₁ / 2) ^ 2))⁻¹
    let C : ℝ≥0∞ := volume (Icc x₁ x₂) ^ q.toReal⁻¹ * K *
      volume (Icc (x₁ - y₁ / 2) (x₂ + y₁ / 2)) ^ (1 - 1 / p.toReal) *
      volume (Icc (y₁ / 2) (y₂ + y₁ / 2))
    have hC : C ≠ ∞ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_) ?_
      · exact hvol_rpow_ne_top measure_Icc_lt_top (inv_nonneg.mpr ENNReal.toReal_nonneg)
      · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      · exact hvol_rpow_ne_top measure_Icc_lt_top hexp_p
      · exact measure_Icc_lt_top.ne
    refine tendsto_zero_of_le_mul hC (fun n => ?_)
      (hconv (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ / 2) (y₂ + y₁ / 2)
        (by linarith) hδ0 (by linarith))
    have h1 := hardyNorm_le_of_bound (q := q) (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂)
      (fun z hz => enorm_le_areaNorm_one (hsub n) hy₁ hz)
    have h2 := areaNorm_one_le_hardyNorm hp (hsub n) (x₁ := x₁ - y₁ / 2) (x₂ := x₂ + y₁ / 2)
      (y₁ := y₁ / 2) (y₂ := y₂ + y₁ / 2) hδ0
    calc OMA.S_mo_296574_c2.hardyNorm q (F n - f) x₁ x₂ y₁ y₂
        ≤ K * OMA.S_mo_296574_c2.areaNorm 1 (F n - f)
            (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ / 2) (y₂ + y₁ / 2) *
            volume (Icc x₁ x₂) ^ q.toReal⁻¹ := h1
      _ ≤ K * (OMA.S_mo_296574_c2.hardyNorm p (F n - f)
              (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ / 2) (y₂ + y₁ / 2) *
              volume (Icc (x₁ - y₁ / 2) (x₂ + y₁ / 2)) ^ (1 - 1 / p.toReal) *
              volume (Icc (y₁ / 2) (y₂ + y₁ / 2))) *
            volume (Icc x₁ x₂) ^ q.toReal⁻¹ := by gcongr
      _ = C * OMA.S_mo_296574_c2.hardyNorm p (F n - f)
            (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ / 2) (y₂ + y₁ / 2) := by
          dsimp [C]; ring
  · intro hconv x₁ x₂ y₁ y₂ hx hy₁ hy₂
    have hδ0 : 0 < y₁ / 2 := by linarith
    let K : ℝ≥0∞ := (ENNReal.ofReal (π * (y₁ / 2) ^ 2))⁻¹
    let C : ℝ≥0∞ := volume (Icc x₁ x₂ ×ℂ Icc y₁ y₂) ^ q.toReal⁻¹ * K *
      volume (Icc (x₁ - y₁ / 2) (x₂ + y₁ / 2) ×ℂ Icc (y₁ / 2) (y₂ + y₁ / 2)) ^ (1 - 1 / p.toReal)
    have hC : C ≠ ∞ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
      · exact hvol_rpow_ne_top (volume_rect_lt_top _ _ _ _) (inv_nonneg.mpr ENNReal.toReal_nonneg)
      · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      · exact hvol_rpow_ne_top (volume_rect_lt_top _ _ _ _) hexp_p
    refine tendsto_zero_of_le_mul hC (fun n => ?_)
      (hconv (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ / 2) (y₂ + y₁ / 2)
        (by linarith) hδ0 (by linarith))
    have h1 := areaNorm_le_of_bound (q := q) (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂)
      (fun z hz => enorm_le_areaNorm_one (hsub n) hy₁ hz)
    have h2 := areaNorm_one_le_areaNorm hp (hsub n) (x₁ := x₁ - y₁ / 2) (x₂ := x₂ + y₁ / 2)
      (y₁ := y₁ / 2) (y₂ := y₂ + y₁ / 2) hδ0
    calc OMA.S_mo_296574_c2.areaNorm q (F n - f) x₁ x₂ y₁ y₂
        ≤ K * OMA.S_mo_296574_c2.areaNorm 1 (F n - f)
            (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ / 2) (y₂ + y₁ / 2) *
            volume (Icc x₁ x₂ ×ℂ Icc y₁ y₂) ^ q.toReal⁻¹ := h1
      _ ≤ K * (OMA.S_mo_296574_c2.areaNorm p (F n - f)
              (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ / 2) (y₂ + y₁ / 2) *
              volume (Icc (x₁ - y₁ / 2) (x₂ + y₁ / 2) ×ℂ Icc (y₁ / 2) (y₂ + y₁ / 2)) ^
                (1 - 1 / p.toReal)) *
            volume (Icc x₁ x₂ ×ℂ Icc y₁ y₂) ^ q.toReal⁻¹ := by gcongr
      _ = C * OMA.S_mo_296574_c2.areaNorm p (F n - f)
            (x₁ - y₁ / 2) (x₂ + y₁ / 2) (y₁ / 2) (y₂ + y₁ / 2) := by
          dsimp [C]; ring

end OMA.P_mo_296574_c2

theorem OMA.solution : type_of% @OMA.S_mo_296574_c2.main :=
  OMA.P_mo_296574_c2.main_proof
