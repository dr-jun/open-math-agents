import OMAStatements.S_mo_431501
import Mathlib

/-!
# Uniqueness of positive solutions of the logistic elliptic equation (Neumann problem)

Source: https://mathoverflow.net/questions/431501
Target: OMA.S_mo_431501.main (statements/mo-431501.lean)
Credit: @dr-jun

Proof via the Brezis-Oswald / Picone identity:
Test the weak formulation for `Y₁` with `φ₁ = Y₁ - Y₂^2 / Y₁` and for `Y₂` with
`φ₂ = Y₂ - Y₁^2 / Y₂` (both globally `C¹` since `Y₁, Y₂ > 0` everywhere on `ℝ^N`), and add.
Pointwise, the gradient sum is a sum of squares
  `(∂_i Y₁ - (Y₁/Y₂) ∂_i Y₂)^2 + (∂_i Y₂ - (Y₂/Y₁) ∂_i Y₁)^2 ≥ 0`,
while the reaction sum equals `-(r / K) * (Y₁ - Y₂)^2 * (Y₁ + Y₂) ≤ 0`.
Integrating over the bounded open set `Ω` forces `∫_Ω (Y₁ - Y₂)^2 (Y₁ + Y₂) = 0`;
by continuity and strict positivity on open balls inside `Ω`, `Y₁ x = Y₂ x` for all `x ∈ Ω`.
-/

namespace OMA.Proof_mo_431501

open MeasureTheory Set

private lemma integrableOn_of_continuous {N : ℕ} {Ω : Set (Fin N → ℝ)}
    (hΩ_bdd : Bornology.IsBounded Ω) {g : (Fin N → ℝ) → ℝ} (hg : Continuous g) :
    IntegrableOn g Ω :=
  (hg.continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure

private lemma fderiv_picone_test {N : ℕ} {u v : (Fin N → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hu_pos : ∀ x, 0 < u x) (x : Fin N → ℝ)
    (w : Fin N → ℝ) :
    fderiv ℝ (fun y => u y - v y ^ 2 / u y) x w =
      fderiv ℝ u x w - (2 * v x * fderiv ℝ v x w * u x - v x ^ 2 * fderiv ℝ u x w) / u x ^ 2 := by
  have h1 : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiable one_ne_zero x).hasFDerivAt
  have h2 : HasFDerivAt v (fderiv ℝ v x) x := (hv.differentiable one_ne_zero x).hasFDerivAt
  have h2sq := h2.pow 2
  have hinv := (hasDerivAt_inv (ne_of_gt (hu_pos x))).comp_hasFDerivAt x h1
  have hdiv := h2sq.mul hinv
  have hsub := h1.sub hdiv
  have heq : (fun y => u y - v y ^ 2 / u y) = (u - (fun y => v y ^ 2) * (fun y => y⁻¹) ∘ u) := by
    funext y; simp [div_eq_mul_inv]
  rw [heq, hsub.fderiv]
  simp only [sub_apply, add_apply, smul_apply, Function.comp_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, inv_eq_one_div]
  have hu_ne : u x ≠ 0 := ne_of_gt (hu_pos x)
  field_simp [hu_ne]
  ring

private lemma picone_sum_eq_sq {a b da db : ℝ} (ha : 0 < a) (hb : 0 < b) :
    da * (da - (2 * b * db * a - b ^ 2 * da) / a ^ 2) +
    db * (db - (2 * a * da * b - a ^ 2 * db) / b ^ 2) =
      (da - a / b * db) ^ 2 + (db - b / a * da) ^ 2 := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  field_simp [ha_ne, hb_ne]
  ring

private lemma reaction_sum_eq {r K a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K) :
    r * a * (1 - a / K) * (a - b ^ 2 / a) +
    r * b * (1 - b / K) * (b - a ^ 2 / b) =
      -(r / K) * (a - b) ^ 2 * (a + b) := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hK_ne : K ≠ 0 := ne_of_gt hK
  field_simp [ha_ne, hb_ne, hK_ne]
  ring

private lemma continuous_partial {N : ℕ} {f : (Fin N → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin N) :
    Continuous (fun x => fderiv ℝ f x (Pi.single i 1)) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma integrableOn_reaction {N : ℕ} {Ω : Set (Fin N → ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {r K u φ : (Fin N → ℝ) → ℝ}
    (hr_meas : Measurable r) (hK_meas : Measurable K)
    {Mr : ℝ} (hMr : ∀ x, |r x| ≤ Mr)
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hK_lb : ∀ x, k₀ < K x)
    (hu_cont : Continuous u) (hφ_cont : Continuous φ) :
    IntegrableOn (fun x => r x * u x * (1 - u x / K x) * φ x) Ω := by
  have hcomp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨Cu, hCu⟩ := hcomp.exists_bound_of_continuousOn hu_cont.continuousOn
  obtain ⟨Cφ, hCφ⟩ := hcomp.exists_bound_of_continuousOn hφ_cont.continuousOn
  have hmeas : AEStronglyMeasurable (fun x => r x * u x * (1 - u x / K x) * φ x)
      (volume.restrict Ω) :=
    (((hr_meas.mul hu_cont.measurable).mul
      (measurable_const.sub (hu_cont.measurable.div hK_meas))).mul
      hφ_cont.measurable).aestronglyMeasurable
  have hvol : volume Ω < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hcomp.measure_lt_top
  set Bu : ℝ := max 0 Cu
  set Bφ : ℝ := max 0 Cφ
  have hBu : 0 ≤ Bu := le_max_left 0 Cu
  have hBφ : 0 ≤ Bφ := le_max_left 0 Cφ
  have hMr0 : 0 ≤ |Mr| := abs_nonneg Mr
  have hC_int : IntegrableOn (fun _ : Fin N → ℝ =>
      |Mr| * Bu * (1 + Bu / k₀) * Bφ) Ω :=
    integrableOn_const (hs := ne_of_lt hvol)
  refine hC_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
  have hxcl : x ∈ closure Ω := subset_closure hx
  have hrx : |r x| ≤ |Mr| := (hMr x).trans (le_abs_self Mr)
  have hux : |u x| ≤ Bu := by
    have h1 : ‖u x‖ ≤ Cu := hCu x hxcl
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_right 0 Cu)
  have hφx : |φ x| ≤ Bφ := by
    have h1 : ‖φ x‖ ≤ Cφ := hCφ x hxcl
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_right 0 Cφ)
  have hKx_pos : 0 < K x := hk₀.trans (hK_lb x)
  have hdiv : |u x / K x| ≤ Bu / k₀ := by
    rw [abs_div, abs_of_pos hKx_pos]
    exact div_le_div₀ hBu hux hk₀ (le_of_lt (hK_lb x))
  have h1uK : |1 - u x / K x| ≤ 1 + Bu / k₀ := by
    calc |1 - u x / K x| ≤ |1| + |u x / K x| := abs_sub _ _
      _ = 1 + |u x / K x| := by rw [abs_one]
      _ ≤ 1 + Bu / k₀ := by linarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have h1 : |r x| * |u x| ≤ |Mr| * Bu :=
    mul_le_mul hrx hux (abs_nonneg _) hMr0
  have h2 : |r x| * |u x| * |1 - u x / K x| ≤ |Mr| * Bu * (1 + Bu / k₀) :=
    mul_le_mul h1 h1uK (abs_nonneg _) (mul_nonneg hMr0 hBu)
  exact mul_le_mul h2 hφx (abs_nonneg _)
    (mul_nonneg (mul_nonneg hMr0 hBu) (by positivity))

end OMA.Proof_mo_431501

theorem OMA.solution : type_of% @OMA.S_mo_431501.main := by
  intro N Ω hΩ_open hΩ_bdd d hd r K hr_meas hK_meas hMr_ex hMK_ex r₀ k₀ hr₀ hk₀ hr_lb hK_lb
    Y₁ Y₂ hY₁_pos hY₂_pos hsol₁ hsol₂ x₀ hx₀
  open MeasureTheory Set OMA.Proof_mo_431501 in
  rcases hMr_ex with ⟨Mr, hMr⟩
  rcases hMK_ex with ⟨MK, hMK⟩
  let φ₁ : (Fin N → ℝ) → ℝ := fun x => Y₁ x - Y₂ x ^ 2 / Y₁ x
  let φ₂ : (Fin N → ℝ) → ℝ := fun x => Y₂ x - Y₁ x ^ 2 / Y₂ x
  have hφ₁_c1 : ContDiff ℝ 1 φ₁ :=
    hsol₁.1.sub ((hsol₂.1.pow 2).div hsol₁.1 (fun x => ne_of_gt (hY₁_pos x)))
  have hφ₂_c1 : ContDiff ℝ 1 φ₂ :=
    hsol₂.1.sub ((hsol₁.1.pow 2).div hsol₂.1 (fun x => ne_of_gt (hY₂_pos x)))
  have hweak₁ := hsol₁.2 φ₁ hφ₁_c1
  have hweak₂ := hsol₂.2 φ₂ hφ₂_c1
  let lhs₁ : (Fin N → ℝ) → ℝ := fun x =>
    d * ∑ i : Fin N, fderiv ℝ Y₁ x (Pi.single i 1) * fderiv ℝ φ₁ x (Pi.single i 1)
  let lhs₂ : (Fin N → ℝ) → ℝ := fun x =>
    d * ∑ i : Fin N, fderiv ℝ Y₂ x (Pi.single i 1) * fderiv ℝ φ₂ x (Pi.single i 1)
  let rhs₁ : (Fin N → ℝ) → ℝ := fun x => r x * Y₁ x * (1 - Y₁ x / K x) * φ₁ x
  let rhs₂ : (Fin N → ℝ) → ℝ := fun x => r x * Y₂ x * (1 - Y₂ x / K x) * φ₂ x
  have hlhs₁_int : IntegrableOn lhs₁ Ω := by
    refine integrableOn_of_continuous hΩ_bdd ?_
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact (continuous_partial hsol₁.1 i).mul (continuous_partial hφ₁_c1 i)
  have hlhs₂_int : IntegrableOn lhs₂ Ω := by
    refine integrableOn_of_continuous hΩ_bdd ?_
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact (continuous_partial hsol₂.1 i).mul (continuous_partial hφ₂_c1 i)
  have hrhs₁_int : IntegrableOn rhs₁ Ω :=
    integrableOn_reaction hΩ_open hΩ_bdd hr_meas hK_meas hMr hk₀ hK_lb
      hsol₁.1.continuous hφ₁_c1.continuous
  have hrhs₂_int : IntegrableOn rhs₂ Ω :=
    integrableOn_reaction hΩ_open hΩ_bdd hr_meas hK_meas hMr hk₀ hK_lb
      hsol₂.1.continuous hφ₂_c1.continuous
  have hsum_eq : (∫ x in Ω, (lhs₁ x + lhs₂ x)) = ∫ x in Ω, (rhs₁ x + rhs₂ x) := by
    rw [integral_add hlhs₁_int hlhs₂_int, integral_add hrhs₁_int hrhs₂_int]
    exact congrArg₂ (· + ·) hweak₁ hweak₂
  have hlhs_nonneg : ∀ x, 0 ≤ lhs₁ x + lhs₂ x := by
    intro x
    have hpt : lhs₁ x + lhs₂ x =
        d * ∑ i : Fin N,
          ((fderiv ℝ Y₁ x (Pi.single i 1) - Y₁ x / Y₂ x * fderiv ℝ Y₂ x (Pi.single i 1)) ^ 2 +
           (fderiv ℝ Y₂ x (Pi.single i 1) - Y₂ x / Y₁ x * fderiv ℝ Y₁ x (Pi.single i 1)) ^ 2) := by
      simp only [lhs₁, lhs₂, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fderiv_picone_test hsol₁.1 hsol₂.1 hY₁_pos x (Pi.single i 1),
          fderiv_picone_test hsol₂.1 hsol₁.1 hY₂_pos x (Pi.single i 1)]
      exact picone_sum_eq_sq (hY₁_pos x) (hY₂_pos x)
    rw [hpt]
    exact mul_nonneg (le_of_lt hd) (Finset.sum_nonneg fun i _ => by positivity)
  have hlhs_int_nonneg : 0 ≤ ∫ x in Ω, (lhs₁ x + lhs₂ x) :=
    integral_nonneg hlhs_nonneg
  have hMK_pos : 0 < MK := by
    have h1 := hK_lb x₀
    have h2 := hMK x₀
    have h3 : K x₀ ≤ MK := (le_abs_self (K x₀)).trans h2
    linarith
  let g : (Fin N → ℝ) → ℝ := fun x => (Y₁ x - Y₂ x) ^ 2 * (Y₁ x + Y₂ x)
  have hg_cont : Continuous g :=
    ((hsol₁.1.continuous.sub hsol₂.1.continuous).pow 2).mul
      (hsol₁.1.continuous.add hsol₂.1.continuous)
  have hg_int : IntegrableOn g Ω := integrableOn_of_continuous hΩ_bdd hg_cont
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (sq_nonneg _) (le_of_lt (add_pos (hY₁_pos x) (hY₂_pos x)))
  have hc_pos : 0 < r₀ / MK := div_pos hr₀ hMK_pos
  have hbound : ∀ x, (r₀ / MK) * g x ≤ -(rhs₁ x + rhs₂ x) := by
    intro x
    have hKx_pos : 0 < K x := hk₀.trans (hK_lb x)
    have hKx_le : K x ≤ MK := (le_abs_self (K x)).trans (hMK x)
    have hreq : -(rhs₁ x + rhs₂ x) = (r x / K x) * g x := by
      have h := reaction_sum_eq (r := r x) (K := K x) (hY₁_pos x) (hY₂_pos x) hKx_pos
      dsimp only [rhs₁, rhs₂, φ₁, φ₂, g]
      linarith
    rw [hreq]
    have hfrac : r₀ / MK ≤ r x / K x :=
      div_le_div₀ (le_of_lt (hr₀.trans (hr_lb x))) (le_of_lt (hr_lb x)) hKx_pos hKx_le
    exact mul_le_mul_of_nonneg_right hfrac (hg_nonneg x)
  have hcg_int : IntegrableOn (fun x => (r₀ / MK) * g x) Ω := hg_int.const_mul (r₀ / MK)
  have hneg_rhs_int : IntegrableOn (fun x => -(rhs₁ x + rhs₂ x)) Ω := (hrhs₁_int.add hrhs₂_int).neg
  have hint_le : (∫ x in Ω, (r₀ / MK) * g x) ≤ ∫ x in Ω, -(rhs₁ x + rhs₂ x) :=
    integral_mono hcg_int hneg_rhs_int hbound
  have hneg_eq : (∫ x in Ω, -(rhs₁ x + rhs₂ x)) = -(∫ x in Ω, (lhs₁ x + lhs₂ x)) := by
    rw [integral_neg, hsum_eq]
  have hint_g_le_zero : (∫ x in Ω, g x) ≤ 0 := by
    rw [integral_const_mul] at hint_le
    have hprod : (r₀ / MK) * (∫ x in Ω, g x) ≤ 0 := by linarith
    nlinarith
  by_contra hne
  have hg_pos : 0 < g x₀ := by
    have hsq : 0 < (Y₁ x₀ - Y₂ x₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    exact mul_pos hsq (add_pos (hY₁_pos x₀) (hY₂_pos x₀))
  have hnhds : {x | g x₀ / 2 < g x} ∈ nhds x₀ :=
    (isOpen_lt continuous_const hg_cont).mem_nhds (half_lt_self hg_pos)
  have hΩ_nhds : Ω ∈ nhds x₀ := hΩ_open.mem_nhds hx₀
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hΩ_nhds hnhds)
  have hball_sub_Ω : Metric.ball x₀ ε ⊆ Ω := fun x hx => (hball hx).1
  have hball_val : ∀ x ∈ Metric.ball x₀ ε, g x₀ / 2 ≤ g x := fun x hx => le_of_lt (hball hx).2
  have hball_int : IntegrableOn g (Metric.ball x₀ ε) := hg_int.mono_set hball_sub_Ω
  have hball_meas_pos : 0 < volume (Metric.ball x₀ ε) :=
    Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hε_pos⟩
  have hball_meas_lt_top : volume (Metric.ball x₀ ε) < ⊤ :=
    measure_ball_lt_top
  have hball_toReal_pos : 0 < (volume (Metric.ball x₀ ε)).toReal :=
    ENNReal.toReal_pos (ne_of_gt hball_meas_pos) (ne_of_lt hball_meas_lt_top)
  have hconst_int : IntegrableOn (fun _ : Fin N → ℝ => g x₀ / 2) (Metric.ball x₀ ε) :=
    integrableOn_const (hs := ne_of_lt hball_meas_lt_top)
  have hlb_ball : (g x₀ / 2) * (volume (Metric.ball x₀ ε)).toReal ≤
      ∫ x in Metric.ball x₀ ε, g x := by
    calc (g x₀ / 2) * (volume (Metric.ball x₀ ε)).toReal
        = ∫ _ in Metric.ball x₀ ε, (g x₀ / 2) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      _ ≤ ∫ x in Metric.ball x₀ ε, g x := by
            refine setIntegral_mono_on hconst_int hball_int Metric.isOpen_ball.measurableSet ?_
            exact hball_val
  have hmono_set : (∫ x in Metric.ball x₀ ε, g x) ≤ ∫ x in Ω, g x :=
    setIntegral_mono_set hg_int (Filter.Eventually.of_forall hg_nonneg)
      (Filter.Eventually.of_forall hball_sub_Ω)
  have hpos_int : 0 < ∫ x in Ω, g x :=
    lt_of_lt_of_le (mul_pos (half_pos hg_pos) hball_toReal_pos) (hlb_ball.trans hmono_set)
  linarith
