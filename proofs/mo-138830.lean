import OMAStatements.S_mo_138830
import Mathlib

-- Complete proof of mo-138830 (biomedical imaging Robin-cylinder modified Helmholtz Green's function)
-- Credit: @dr-jun

namespace OMA.P_mo_138830

open OMA.S_mo_138830
open Filter MeasureTheory Topology Set
open scoped BigOperators

/-! ### 1. Modified Bessel Power Series `I0Sq`, Derivatives, and ODE -/

private noncomputable def coeff0 (n : ℕ) : ℝ :=
  1 / ((4 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2))

private noncomputable def coeff1 (n : ℕ) : ℝ :=
  1 / ((4 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * ((n + 1).factorial : ℝ))

private noncomputable def coeff2 (n : ℕ) : ℝ :=
  1 / ((4 : ℝ) ^ (n + 2) * (n.factorial : ℝ) * ((n + 2).factorial : ℝ))

private noncomputable def I0Sq (s : ℝ) : ℝ :=
  ∑' n : ℕ, coeff0 n * s ^ n

private noncomputable def I0Sq1 (s : ℝ) : ℝ :=
  ∑' n : ℕ, coeff1 n * s ^ n

private noncomputable def I0Sq2 (s : ℝ) : ℝ :=
  ∑' n : ℕ, coeff2 n * s ^ n

private lemma coeff0_nonneg (n : ℕ) : 0 ≤ coeff0 n := by
  unfold coeff0; positivity

private lemma coeff1_nonneg (n : ℕ) : 0 ≤ coeff1 n := by
  unfold coeff1; positivity

private lemma coeff2_nonneg (n : ℕ) : 0 ≤ coeff2 n := by
  unfold coeff2; positivity

private lemma coeff0_le_inv_fact (n : ℕ) : coeff0 n ≤ 1 / (n.factorial : ℝ) := by
  unfold coeff0
  have hf : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hden : (n.factorial : ℝ) ≤ (4 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (n.factorial : ℝ)]
  exact one_div_le_one_div_of_le (by positivity) hden

private lemma coeff1_le_inv_fact (n : ℕ) : coeff1 n ≤ 1 / (n.factorial : ℝ) := by
  unfold coeff1
  have hf1 : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (n + 1))
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
  have hden : (n.factorial : ℝ) ≤ (4 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * ((n + 1).factorial : ℝ) := by
    have h1 : (n.factorial : ℝ) ≤ (4 : ℝ) ^ (n + 1) * (n.factorial : ℝ) := by nlinarith
    nlinarith
  exact one_div_le_one_div_of_le hf hden

private lemma coeff2_le_inv_fact (n : ℕ) : coeff2 n ≤ 1 / (n.factorial : ℝ) := by
  unfold coeff2
  have hf2 : (1 : ℝ) ≤ ((n + 2).factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (n + 2))
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (n + 2) := one_le_pow₀ (by norm_num)
  have hden : (n.factorial : ℝ) ≤ (4 : ℝ) ^ (n + 2) * (n.factorial : ℝ) * ((n + 2).factorial : ℝ) := by
    have h1 : (n.factorial : ℝ) ≤ (4 : ℝ) ^ (n + 2) * (n.factorial : ℝ) := by nlinarith
    nlinarith
  exact one_div_le_one_div_of_le hf hden

private lemma summable_coeff0_pow (s : ℝ) : Summable (fun n : ℕ => coeff0 n * s ^ n) := by
  apply Summable.of_norm_bounded (g := fun n : ℕ => |s| ^ n / (n.factorial : ℝ))
  · exact Real.summable_pow_div_factorial |s|
  · intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coeff0_nonneg n), abs_pow]
    have h := mul_le_mul_of_nonneg_right (coeff0_le_inv_fact n) (pow_nonneg (abs_nonneg s) n)
    simpa [one_div, div_eq_inv_mul] using h

private lemma summable_coeff1_pow (s : ℝ) : Summable (fun n : ℕ => coeff1 n * s ^ n) := by
  apply Summable.of_norm_bounded (g := fun n : ℕ => |s| ^ n / (n.factorial : ℝ))
  · exact Real.summable_pow_div_factorial |s|
  · intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coeff1_nonneg n), abs_pow]
    have h := mul_le_mul_of_nonneg_right (coeff1_le_inv_fact n) (pow_nonneg (abs_nonneg s) n)
    simpa [one_div, div_eq_inv_mul] using h

private lemma summable_coeff2_pow (s : ℝ) : Summable (fun n : ℕ => coeff2 n * s ^ n) := by
  apply Summable.of_norm_bounded (g := fun n : ℕ => |s| ^ n / (n.factorial : ℝ))
  · exact Real.summable_pow_div_factorial |s|
  · intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coeff2_nonneg n), abs_pow]
    have h := mul_le_mul_of_nonneg_right (coeff2_le_inv_fact n) (pow_nonneg (abs_nonneg s) n)
    simpa [one_div, div_eq_inv_mul] using h

private lemma coeff0_deriv_step (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * coeff0 (n + 1) = coeff1 n := by
  unfold coeff0 coeff1
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  rw [hfac]
  field_simp [hn1, hnf, h4]

private lemma coeff1_deriv_step (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * coeff1 (n + 1) = coeff2 n := by
  unfold coeff1 coeff2
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hnf2 : ((n + 2).factorial : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ (n + 2) ≠ 0 := by positivity
  rw [hfac]
  field_simp [hn1, hnf, hnf2, h4]

private lemma coeff_ode_step (n : ℕ) :
    coeff1 (n + 1) + coeff2 n = (1 / 4 : ℝ) * coeff0 (n + 1) := by
  unfold coeff0 coeff1 coeff2
  have hfac1 : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  have hfac2 : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (n + 1)
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have h4' : (4 : ℝ) ^ (n + 2) = 4 * (4 : ℝ) ^ (n + 1) := by ring
  rw [h4', hfac2, hfac1]
  push_cast
  field_simp [hnf, hn1, hn2, h4]
  ring

private lemma hasDerivAt_I0Sq (s : ℝ) : HasDerivAt I0Sq (I0Sq1 s) s := by
  set R : ℝ := |s| + 1
  have hR : 0 ≤ R := by positivity
  set g : ℕ → ℝ → ℝ := fun n x => coeff0 n * x ^ n
  set g' : ℕ → ℝ → ℝ := fun n x =>
    match n with
    | 0 => 0
    | k + 1 => coeff1 k * x ^ k
  set u : ℕ → ℝ := fun n =>
    match n with
    | 0 => 0
    | k + 1 => coeff1 k * R ^ k
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact summable_coeff1_pow R
  have hraw : HasDerivAt (fun z => ∑' n, g n z) (∑' n, g' n s) s := by
    apply hasDerivAt_tsum_of_isPreconnected (t := Metric.ball s 1) (y₀ := s) hu
      Metric.isOpen_ball (convex_ball s 1).isPreconnected
    · intro n y _
      cases n with
      | zero =>
        simpa [g, g'] using hasDerivAt_const y (coeff0 0 * 1)
      | succ k =>
        have hd := ((hasDerivAt_pow (k + 1) y).const_mul (coeff0 (k + 1)))
        have hstep : coeff0 (k + 1) * (((k + 1 : ℕ) : ℝ) * y ^ k) = coeff1 k * y ^ k := by
          have := coeff0_deriv_step k
          linarith [congrArg (fun c => c * y ^ k) this]
        simpa [g, g'] using hd.congr_deriv hstep
    · intro n y hy
      cases n with
      | zero => simp [g', u]
      | succ k =>
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coeff1_nonneg k), abs_pow]
        have hyR : |y| ≤ R := by
          rw [Metric.mem_ball, Real.dist_eq] at hy
          have := abs_sub_abs_le_abs_sub y s
          linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hyR k) (coeff1_nonneg k)
    · exact Metric.mem_ball_self (by norm_num)
    · exact summable_coeff0_pow s
    · exact Metric.mem_ball_self (by norm_num)
  have hsum : (∑' n, g' n s) = I0Sq1 s := by
    have hgs : Summable (fun n => g' n s) := by
      rw [← summable_nat_add_iff 1]
      exact summable_coeff1_pow s
    rw [hgs.tsum_eq_zero_add]
    simp [g', I0Sq1]
  change HasDerivAt (fun z => ∑' n, g n z) (I0Sq1 s) s
  rw [← hsum]
  exact hraw

private lemma hasDerivAt_I0Sq1 (s : ℝ) : HasDerivAt I0Sq1 (I0Sq2 s) s := by
  set R : ℝ := |s| + 1
  set g : ℕ → ℝ → ℝ := fun n x => coeff1 n * x ^ n
  set g' : ℕ → ℝ → ℝ := fun n x =>
    match n with
    | 0 => 0
    | k + 1 => coeff2 k * x ^ k
  set u : ℕ → ℝ := fun n =>
    match n with
    | 0 => 0
    | k + 1 => coeff2 k * R ^ k
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact summable_coeff2_pow R
  have hraw : HasDerivAt (fun z => ∑' n, g n z) (∑' n, g' n s) s := by
    apply hasDerivAt_tsum_of_isPreconnected (t := Metric.ball s 1) (y₀ := s) hu
      Metric.isOpen_ball (convex_ball s 1).isPreconnected
    · intro n y _
      cases n with
      | zero =>
        simpa [g, g'] using hasDerivAt_const y (coeff1 0 * 1)
      | succ k =>
        have hd := ((hasDerivAt_pow (k + 1) y).const_mul (coeff1 (k + 1)))
        have hstep : coeff1 (k + 1) * (((k + 1 : ℕ) : ℝ) * y ^ k) = coeff2 k * y ^ k := by
          have := coeff1_deriv_step k
          linarith [congrArg (fun c => c * y ^ k) this]
        simpa [g, g'] using hd.congr_deriv hstep
    · intro n y hy
      cases n with
      | zero => simp [g', u]
      | succ k =>
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coeff2_nonneg k), abs_pow]
        have hyR : |y| ≤ R := by
          rw [Metric.mem_ball, Real.dist_eq] at hy
          have := abs_sub_abs_le_abs_sub y s
          linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hyR k) (coeff2_nonneg k)
    · exact Metric.mem_ball_self (by norm_num)
    · exact summable_coeff1_pow s
    · exact Metric.mem_ball_self (by norm_num)
  have hsum : (∑' n, g' n s) = I0Sq2 s := by
    have hgs : Summable (fun n => g' n s) := by
      rw [← summable_nat_add_iff 1]
      exact summable_coeff2_pow s
    rw [hgs.tsum_eq_zero_add]
    simp [g', I0Sq2]
  change HasDerivAt (fun z => ∑' n, g n z) (I0Sq2 s) s
  rw [← hsum]
  exact hraw

private lemma continuous_I0Sq2 : Continuous I0Sq2 := by
  rw [continuous_iff_continuousAt]
  intro s
  have hopen : IsOpen (Metric.ball s 1) := Metric.isOpen_ball
  have hcont_on : ContinuousOn I0Sq2 (Metric.ball s 1) := by
    apply continuousOn_tsum (u := fun n => coeff2 n * (|s| + 1) ^ n)
    · intro n
      exact (continuous_const.mul (continuous_pow n)).continuousOn
    · exact summable_coeff2_pow (|s| + 1)
    · intro n y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coeff2_nonneg n), abs_pow]
      have hyR : |y| ≤ |s| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        have := abs_sub_abs_le_abs_sub y s
        linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hyR n) (coeff2_nonneg n)
  exact hcont_on.continuousAt (hopen.mem_nhds (Metric.mem_ball_self (by norm_num)))

private lemma contDiff_I0Sq : ContDiff ℝ 2 I0Sq := by
  refine (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr ⟨fun s => (hasDerivAt_I0Sq s).differentiableAt, by simp, ?_⟩
  have hd1 : deriv I0Sq = I0Sq1 := funext (fun s => (hasDerivAt_I0Sq s).deriv)
  rw [hd1]
  refine (contDiff_succ_iff_deriv (n := (0 : ℕ))).mpr ⟨fun s => (hasDerivAt_I0Sq1 s).differentiableAt, by simp, ?_⟩
  have hd2 : deriv I0Sq1 = I0Sq2 := funext (fun s => (hasDerivAt_I0Sq1 s).deriv)
  rw [hd2]
  exact contDiff_zero.mpr continuous_I0Sq2

private lemma I0Sq_ode (s : ℝ) : s * I0Sq2 s + I0Sq1 s = (1 / 4 : ℝ) * I0Sq s := by
  have h1 : Summable (fun n => coeff1 n * s ^ n) := summable_coeff1_pow s
  have h2 : Summable (fun n => coeff2 n * s ^ n) := summable_coeff2_pow s
  have h0 : Summable (fun n => coeff0 n * s ^ n) := summable_coeff0_pow s
  have h1_shift : Summable (fun n => coeff1 (n + 1) * s ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr h1
  have h2_mul : Summable (fun n => s * (coeff2 n * s ^ n)) := h2.mul_left s
  have h0_shift : Summable (fun n => coeff0 (n + 1) * s ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr h0
  rw [I0Sq, I0Sq1, I0Sq2, h1.tsum_eq_zero_add, h0.tsum_eq_zero_add, ← tsum_mul_left]
  have hcomb :
      (∑' n, s * (coeff2 n * s ^ n)) + (coeff1 0 * s ^ 0 + ∑' n, coeff1 (n + 1) * s ^ (n + 1)) =
      coeff1 0 * s ^ 0 + ∑' n, (s * (coeff2 n * s ^ n) + coeff1 (n + 1) * s ^ (n + 1)) := by
    rw [h2_mul.tsum_add h1_shift]
    ring
  rw [hcomb]
  have hzero : coeff1 0 * s ^ 0 = (1 / 4 : ℝ) * (coeff0 0 * s ^ 0) := by
    simp [coeff0, coeff1]
  have htail :
      (∑' n, (s * (coeff2 n * s ^ n) + coeff1 (n + 1) * s ^ (n + 1))) =
      (1 / 4 : ℝ) * ∑' n, coeff0 (n + 1) * s ^ (n + 1) := by
    rw [← tsum_mul_left]
    congr 1
    funext n
    have hst := coeff_ode_step n
    have hpow : s ^ (n + 1) = s * s ^ n := by ring
    rw [hpow]
    linear_combination s * s ^ n * hst
  rw [hzero, htail]
  ring

private lemma besselI0_eq_I0Sq (t : ℝ) : besselI0 t = I0Sq (t ^ 2) := by
  unfold besselI0 I0Sq coeff0
  congr 1
  funext n
  have hpow : (t / 2) ^ (2 * n) = (t ^ 2) ^ n / (4 : ℝ) ^ n := by
    rw [pow_mul, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, div_pow]
  rw [hpow]
  field_simp

private lemma besselI1_eq_I0Sq1 (t : ℝ) : besselI1 t = 2 * t * I0Sq1 (t ^ 2) := by
  unfold besselI1 I0Sq1 coeff1
  rw [← tsum_mul_left]
  congr 1
  funext n
  have hpow : (t / 2) ^ (2 * n + 1) = (t / 2) * ((t ^ 2) ^ n / (4 : ℝ) ^ n) := by
    rw [pow_succ, pow_mul, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, div_pow]
    ring
  have h4 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by ring
  rw [hpow, h4]
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hnf1 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hnf, hnf1, h4n]
  ring

private lemma one_le_besselI0 (t : ℝ) : 1 ≤ besselI0 t := by
  rw [besselI0_eq_I0Sq]
  have hs := summable_coeff0_pow (t ^ 2)
  rw [I0Sq, hs.tsum_eq_zero_add]
  have h0 : coeff0 0 * (t ^ 2) ^ 0 = 1 := by simp [coeff0]
  have htail : 0 ≤ ∑' n, coeff0 (n + 1) * (t ^ 2) ^ (n + 1) := by
    apply tsum_nonneg
    intro n
    exact mul_nonneg (coeff0_nonneg _) (pow_nonneg (sq_nonneg t) _)
  linarith

private lemma besselI0_mono {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    besselI0 t₁ ≤ besselI0 t₂ := by
  rw [besselI0_eq_I0Sq, besselI0_eq_I0Sq]
  apply (summable_coeff0_pow (t₁ ^ 2)).tsum_le_tsum _ (summable_coeff0_pow (t₂ ^ 2))
  intro n
  have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg t₁) hsq n) (coeff0_nonneg n)

private lemma besselI1_pos {t : ℝ} (ht : 0 < t) : 0 < besselI1 t := by
  rw [besselI1_eq_I0Sq1]
  have hs := summable_coeff1_pow (t ^ 2)
  rw [I0Sq1, hs.tsum_eq_zero_add]
  have h0 : coeff1 0 * (t ^ 2) ^ 0 = 1 / 4 := by simp [coeff1]
  have htail : 0 ≤ ∑' n, coeff1 (n + 1) * (t ^ 2) ^ (n + 1) := by
    apply tsum_nonneg
    intro n
    exact mul_nonneg (coeff1_nonneg _) (pow_nonneg (sq_nonneg t) _)
  nlinarith

/-! ### 2. The 2D Radial Eigenmode `v(x) = I₀(k ‖x‖)` -/

private lemma norm_sq_R2 (x : R2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private noncomputable def radialArg (k : ℝ) (x : R2) : ℝ :=
  k ^ 2 * (x 0 ^ 2 + x 1 ^ 2)

private noncomputable def besselMode (k : ℝ) (x : R2) : ℝ :=
  I0Sq (radialArg k x)

private lemma besselMode_eq_besselI0 (k : ℝ) (x : R2) :
    besselMode k x = besselI0 (k * ‖x‖) := by
  rw [besselI0_eq_I0Sq, besselMode, radialArg, mul_pow, norm_sq_R2]

private lemma hasFDerivAt_radialArg (k : ℝ) (x : R2) :
    HasFDerivAt (radialArg k)
      ((2 * k ^ 2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
       (2 * k ^ 2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have h0 : HasFDerivAt (fun y : R2 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun y : R2 => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have h0sq : HasFDerivAt (fun y : R2 => y 0 ^ 2) ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    have hm := h0.mul h0
    have hfun : ((fun y : R2 => y 0) * fun y : R2 => y 0) = fun y : R2 => y 0 ^ 2 := by
      funext y; simp [sq]
    rw [hfun] at hm
    have heq : (2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) =
        x 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + x 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
      ext h; simp; ring
    rw [heq]
    exact hm
  have h1sq : HasFDerivAt (fun y : R2 => y 1 ^ 2) ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    have hm := h1.mul h1
    have hfun : ((fun y : R2 => y 1) * fun y : R2 => y 1) = fun y : R2 => y 1 ^ 2 := by
      funext y; simp [sq]
    rw [hfun] at hm
    have heq : (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) =
        x 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) + x 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      ext h; simp; ring
    rw [heq]
    exact hm
  have hsum := (h0sq.add h1sq).const_mul (k ^ 2)
  have heq : (2 * k ^ 2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (2 * k ^ 2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) =
      k ^ 2 • ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
               (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
    ext h; simp; ring
  rw [heq]
  exact hsum

private lemma contDiff_radialArg (k : ℝ) : ContDiff ℝ 2 (radialArg k) := by
  unfold radialArg
  have h0 : ContDiff ℝ 2 (fun x : R2 => x 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ 2 (fun x : R2 => x 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact contDiff_const.mul ((h0.pow 2).add (h1.pow 2))

private lemma contDiff_besselMode (k : ℝ) : ContDiff ℝ 2 (besselMode k) :=
  contDiff_I0Sq.comp (contDiff_radialArg k)

private lemma hasFDerivAt_besselMode (k : ℝ) (x : R2) :
    HasFDerivAt (besselMode k)
      (I0Sq1 (radialArg k x) •
        ((2 * k ^ 2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
         (2 * k ^ 2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x :=
  (hasDerivAt_I0Sq (radialArg k x)).comp_hasFDerivAt x (hasFDerivAt_radialArg k x)

private lemma partialDeriv_besselMode (k : ℝ) (i : Fin 2) (x : R2) :
    partialDeriv i (besselMode k) x = 2 * k ^ 2 * x i * I0Sq1 (radialArg k x) := by
  unfold partialDeriv basisVec
  rw [(hasFDerivAt_besselMode k x).fderiv]
  fin_cases i <;> simp <;> ring

private lemma partialDeriv2_besselMode (k : ℝ) (i : Fin 2) (x : R2) :
    partialDeriv i (partialDeriv i (besselMode k)) x =
      2 * k ^ 2 * I0Sq1 (radialArg k x) + 4 * k ^ 4 * x i ^ 2 * I0Sq2 (radialArg k x) := by
  have hfun : partialDeriv i (besselMode k) = fun y : R2 => (2 * k ^ 2 * y i) * I0Sq1 (radialArg k y) :=
    funext (partialDeriv_besselMode k i)
  rw [partialDeriv, hfun]
  have hlin : HasFDerivAt (fun y : R2 => 2 * k ^ 2 * y i)
      ((2 * k ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul (2 * k ^ 2)
  have hcomp : HasFDerivAt (fun y : R2 => I0Sq1 (radialArg k y))
      (I0Sq2 (radialArg k x) •
        ((2 * k ^ 2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
         (2 * k ^ 2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x :=
    (hasDerivAt_I0Sq1 (radialArg k x)).comp_hasFDerivAt x (hasFDerivAt_radialArg k x)
  have hprod := hlin.mul hcomp
  change HasFDerivAt (fun y : R2 => 2 * k ^ 2 * y i * I0Sq1 (radialArg k y)) _ x at hprod
  rw [hprod.fderiv]
  unfold basisVec
  fin_cases i <;> simp <;> ring

private lemma laplacian2D_besselMode (k : ℝ) (x : R2) :
    laplacian2D (besselMode k) x = k ^ 2 * besselMode k x := by
  rw [laplacian2D, Fin.sum_univ_two, partialDeriv2_besselMode, partialDeriv2_besselMode]
  have hode := I0Sq_ode (radialArg k x)
  dsimp only [besselMode, radialArg] at hode ⊢
  linear_combination 4 * k ^ 2 * hode

private lemma outwardNormalDeriv_besselMode {a k : ℝ} (ha : 0 < a) {x : R2}
    (hx : x ∈ boundaryCircle a) :
    outwardNormalDeriv a (besselMode k) x = k * besselI1 (k * a) := by
  unfold outwardNormalDeriv
  rw [(hasFDerivAt_besselMode k x).fderiv]
  have hnorm : ‖x‖ = a := by
    simpa [boundaryCircle, Metric.mem_sphere, dist_zero_right] using hx
  have hsq : x 0 ^ 2 + x 1 ^ 2 = a ^ 2 := by
    rw [← norm_sq_R2, hnorm]
  have harg : radialArg k x = (k * a) ^ 2 := by
    unfold radialArg
    rw [hsq]
    ring
  rw [besselI1_eq_I0Sq1, ← harg]
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    EuclideanSpace.proj, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have halg : I0Sq1 (radialArg k x) * (2 * k ^ 2 * x 0 * (a⁻¹ * x 0) + 2 * k ^ 2 * x 1 * (a⁻¹ * x 1)) =
      2 * k ^ 2 * a⁻¹ * (x 0 ^ 2 + x 1 ^ 2) * I0Sq1 (radialArg k x) := by ring
  rw [halg, hsq]
  field_simp [ha_ne]

private lemma besselMode_robin_bc {a k : ℝ} (ha : 0 < a) (hk : 0 < k) {x : R2}
    (hx : x ∈ boundaryCircle a) :
    besselMode k x - resonantRobinLength a k * outwardNormalDeriv a (besselMode k) x = 0 := by
  have hnorm : ‖x‖ = a := by
    simpa [boundaryCircle, Metric.mem_sphere, dist_zero_right] using hx
  rw [besselMode_eq_besselI0, hnorm, outwardNormalDeriv_besselMode ha hx, resonantRobinLength]
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have hI1_ne : besselI1 (k * a) ≠ 0 := ne_of_gt (besselI1_pos (mul_pos hk ha))
  field_simp [hk_ne, hI1_ne]
  ring

/-! ### 3. Explicit Quintic `C²` Compactly Supported Bump Function -/

private def qPoly (t : ℝ) : ℝ := (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2)
private def qPoly1 (t : ℝ) : ℝ := -30 * t ^ 2 * (1 - t) ^ 2
private def qPoly2 (t : ℝ) : ℝ := -60 * t * (1 - t) * (1 - 2 * t)

private lemma hasDerivAt_qPoly (t : ℝ) : HasDerivAt qPoly (qPoly1 t) t := by
  unfold qPoly qPoly1
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) ^ 3) (3 * (1 - t) ^ 2 * (-1)) t := by
    have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
      (hasDerivAt_id t).const_sub 1
    simpa [Function.comp_def] using (hasDerivAt_pow 3 (1 - t)).comp t ha
  have h2 : HasDerivAt (fun x : ℝ => 1 + 3 * x + 6 * x ^ 2) (3 + 12 * t) t := by
    have ha : HasDerivAt (fun x : ℝ => 1 + 3 * x) (3 * 1) t :=
      ((hasDerivAt_id t).const_mul 3).const_add 1
    have hb : HasDerivAt (fun x : ℝ => 6 * x ^ 2) (6 * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul 6
    exact (ha.add hb).congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by ring)

private lemma hasDerivAt_qPoly1 (t : ℝ) : HasDerivAt qPoly1 (qPoly2 t) t := by
  unfold qPoly1 qPoly2
  have h1 : HasDerivAt (fun x : ℝ => -30 * x ^ 2) (-30 * (2 * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul (-30)
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - t) ^ (2 - 1) * (-1)) t := by
    have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
      (hasDerivAt_id t).const_sub 1
    simpa [Function.comp_def] using (hasDerivAt_pow 2 (1 - t)).comp t ha
  exact (h1.mul h2).congr_deriv (by ring)

private noncomputable def bump (t : ℝ) : ℝ :=
  if |t| < 1 then qPoly |t| else 0

private noncomputable def bump1 (t : ℝ) : ℝ :=
  if t ≤ -1 then 0 else if t < 0 then -qPoly1 (-t) else if t < 1 then qPoly1 t else 0

private noncomputable def bump2 (t : ℝ) : ℝ :=
  if |t| < 1 then qPoly2 |t| else 0

private lemma hasDerivAt_bump (t : ℝ) : HasDerivAt bump (bump1 t) t := by
  by_cases hneg1 : t < -1
  · have hev : bump =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hneg1] with x hx
      have : ¬ |x| < 1 := by rw [abs_of_neg (by linarith)]; linarith
      simp [bump, this]
    have hb1 : bump1 t = 0 := by simp [bump1, le_of_lt hneg1]
    rw [hb1]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · push Not at hneg1
    by_cases heqm1 : t = -1
    · subst heqm1
      have hb1 : bump1 (-1) = 0 := by simp [bump1]
      rw [hb1, hasDerivAt_iff_tendsto_slope_zero]
      rw [Metric.tendsto_nhds]
      intro ε hε
      refine Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds
        (Ioo_mem_nhds (a := -min 1 (ε / 60)) (b := min 1 (ε / 60))
          (neg_lt_zero.mpr (by positivity)) (by positivity))) ?_
      intro h hh
      by_cases hh0 : h = 0
      · simp [hh0, hε]
      · simp only [bump, show |(-1 : ℝ)| = 1 by norm_num, lt_self_iff_false,
          ↓reduceIte, sub_zero, Real.dist_eq, smul_eq_mul]
        by_cases hle : h ≤ 0
        · have hnot : ¬ |-1 + h| < 1 := by rw [abs_of_neg (by linarith)]; linarith
          simp [hnot, hε]
        · push Not at hle
          have hlt1 : h < 1 := lt_of_lt_of_le hh.2 (min_le_left _ _)
          have hlt_eps : h < ε / 60 := lt_of_lt_of_le hh.2 (min_le_right _ _)
          have habs : |-1 + h| = 1 - h := by rw [abs_of_neg (by linarith)]; ring
          rw [habs, if_pos (by linarith : 1 - h < 1)]
          unfold qPoly
          have hval : h⁻¹ * ((1 - (1 - h)) ^ 3 * (1 + 3 * (1 - h) + 6 * (1 - h) ^ 2)) =
              h ^ 2 * (10 - 15 * h + 6 * h ^ 2) := by
            field_simp [ne_of_gt hle]; ring
          rw [hval, abs_of_nonneg (by nlinarith [sq_nonneg h, sq_nonneg (1 - h)])]
          have hpoly : 10 - 15 * h + 6 * h ^ 2 ≤ 16 := by nlinarith
          have hh2 : h ^ 2 ≤ h := by nlinarith
          nlinarith
    · have hgt_m1 : -1 < t := lt_of_le_of_ne hneg1 (Ne.symm heqm1)
      by_cases hlt0 : t < 0
      · have hev : bump =ᶠ[𝓝 t] fun x => qPoly (-x) := by
          filter_upwards [Ioo_mem_nhds hgt_m1 hlt0] with x hx
          have habs : |x| = -x := abs_of_neg hx.2
          have hmem : |x| < 1 := by rw [habs]; linarith [hx.1]
          unfold bump; rw [if_pos hmem, habs]
        have hb1 : bump1 t = -qPoly1 (-t) := by
          simp [bump1, not_le.mpr hgt_m1, hlt0]
        rw [hb1]
        have hd := (hasDerivAt_qPoly (-t)).comp t (hasDerivAt_neg t)
        simpa using hd.congr_of_eventuallyEq hev
      · push Not at hlt0
        by_cases heq0 : t = 0
        · subst heq0
          have hb1 : bump1 0 = 0 := by simp [bump1, qPoly1]
          rw [hb1, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
          intro ε hε
          refine Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds
            (Ioo_mem_nhds (a := -min 1 (ε / 60)) (b := min 1 (ε / 60))
              (neg_lt_zero.mpr (by positivity)) (by positivity))) ?_
          intro h hh
          by_cases hh0 : h = 0
          · simp [hh0, hε]
          · have habs_lt1 : |h| < 1 := abs_lt.mpr
              ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hh.1,
               lt_of_lt_of_le hh.2 (min_le_left _ _)⟩
            have habs_eps : |h| < ε / 60 := abs_lt.mpr
              ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hh.1,
               lt_of_lt_of_le hh.2 (min_le_right _ _)⟩
            simp only [zero_add, bump, habs_lt1, ↓reduceIte, abs_zero, zero_lt_one, qPoly,
              sub_zero, mul_zero, add_zero, one_pow, Real.dist_eq, smul_eq_mul]
            have hval : h⁻¹ * ((1 - |h|) ^ 3 * (1 + 3 * |h| + 6 * |h| ^ 2) - 1 * (1 + 6 * 0 ^ 2)) =
                -(|h| ^ 3 * (10 - 15 * |h| + 6 * |h| ^ 2)) / h := by
              field_simp [hh0]; ring
            rw [hval, abs_div, abs_neg, abs_mul, abs_pow, abs_abs]
            have hpoly_nn : 0 ≤ 10 - 15 * |h| + 6 * |h| ^ 2 := by nlinarith [sq_nonneg (|h| - 1)]
            rw [abs_of_nonneg hpoly_nn]
            have hsimp : |h| ^ 3 * (10 - 15 * |h| + 6 * |h| ^ 2) / |h| =
                |h| ^ 2 * (10 - 15 * |h| + 6 * |h| ^ 2) := by
              have hne : |h| ≠ 0 := abs_ne_zero.mpr hh0
              field_simp [hne]
            rw [hsimp]
            have hpoly_le : 10 - 15 * |h| + 6 * |h| ^ 2 ≤ 16 := by nlinarith [abs_nonneg h]
            have hsq_le : |h| ^ 2 ≤ |h| := by nlinarith [abs_nonneg h]
            nlinarith
        · have hgt0 : 0 < t := lt_of_le_of_ne hlt0 (Ne.symm heq0)
          by_cases hlt1 : t < 1
          · have hev : bump =ᶠ[𝓝 t] qPoly := by
              filter_upwards [Ioo_mem_nhds hgt0 hlt1] with x hx
              have habs : |x| = x := abs_of_pos hx.1
              have hmem : |x| < 1 := by rw [habs]; exact hx.2
              unfold bump; rw [if_pos hmem, habs]
            have hb1 : bump1 t = qPoly1 t := by
              simp [bump1, show ¬ t ≤ -1 by linarith, show ¬ t < 0 by linarith, hlt1]
            rw [hb1]
            exact (hasDerivAt_qPoly t).congr_of_eventuallyEq hev
          · push Not at hlt1
            by_cases heq1 : t = 1
            · subst heq1
              have hb1 : bump1 1 = 0 := by simp [bump1]
              rw [hb1, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
              intro ε hε
              refine Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds
                (Ioo_mem_nhds (a := -min 1 (ε / 60)) (b := min 1 (ε / 60))
                  (neg_lt_zero.mpr (by positivity)) (by positivity))) ?_
              intro h hh
              by_cases hh0 : h = 0
              · simp [hh0, hε]
              · simp only [bump, abs_one, lt_self_iff_false, ↓reduceIte, sub_zero, Real.dist_eq,
                  smul_eq_mul]
                by_cases hge : 0 ≤ h
                · have hnot : ¬ |1 + h| < 1 := by rw [abs_of_pos (by linarith)]; linarith
                  simp [hnot, hε]
                · push Not at hge
                  have hgt_m1 : -1 < h := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hh.1
                  have hgt_eps : -(ε / 60) < h := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hh.1
                  have habs : |1 + h| = 1 + h := abs_of_pos (by linarith)
                  rw [habs, if_pos (by linarith : 1 + h < 1)]
                  unfold qPoly
                  set u := -h
                  have hu0 : 0 < u := by linarith
                  have hu1 : u < 1 := by linarith
                  have hu_eps : u < ε / 60 := by linarith
                  have hval : h⁻¹ * ((1 - (1 + h)) ^ 3 * (1 + 3 * (1 + h) + 6 * (1 + h) ^ 2)) =
                      -(u ^ 2 * (10 - 15 * u + 6 * u ^ 2)) := by
                    have hh_eq : h = -u := by ring
                    rw [hh_eq]
                    field_simp [ne_of_gt hu0]
                    ring
                  rw [hval, abs_neg, abs_of_nonneg (by nlinarith [sq_nonneg u, sq_nonneg (1 - u)])]
                  have hpoly : 10 - 15 * u + 6 * u ^ 2 ≤ 16 := by nlinarith
                  have hu2 : u ^ 2 ≤ u := by nlinarith
                  nlinarith
            · have hgt1 : 1 < t := lt_of_le_of_ne hlt1 (Ne.symm heq1)
              have hev : bump =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
                filter_upwards [lt_mem_nhds hgt1] with x hx
                have : ¬ |x| < 1 := by rw [abs_of_pos (by linarith)]; linarith
                simp [bump, this]
              have hb1 : bump1 t = 0 := by
                simp [bump1, show ¬ t ≤ -1 by linarith, show ¬ t < 0 by linarith, show ¬ t < 1 by linarith]
              rw [hb1]
              exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_bump1 (t : ℝ) : HasDerivAt bump1 (bump2 t) t := by
  by_cases hneg1 : t < -1
  · have hev : bump1 =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hneg1] with x hx
      simp [bump1, le_of_lt hx]
    have hb2 : bump2 t = 0 := by
      have : ¬ |t| < 1 := by rw [abs_of_neg (by linarith)]; linarith
      simp [bump2, this]
    rw [hb2]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · push Not at hneg1
    by_cases heqm1 : t = -1
    · subst heqm1
      have hb2 : bump2 (-1) = 0 := by simp [bump2]
      rw [hb2, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
      intro ε hε
      refine Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds
        (Ioo_mem_nhds (a := -min 1 (ε / 120)) (b := min 1 (ε / 120))
          (neg_lt_zero.mpr (by positivity)) (by positivity))) ?_
      intro h hh
      by_cases hh0 : h = 0
      · simp [hh0, hε]
      · simp only [bump1, le_refl, ↓reduceIte, sub_zero, Real.dist_eq, smul_eq_mul]
        by_cases hle : h ≤ 0
        · simp [show -1 + h ≤ -1 by linarith, hε]
        · push Not at hle
          have hlt1 : h < 1 := lt_of_lt_of_le hh.2 (min_le_left _ _)
          have hlt_eps : h < ε / 120 := lt_of_lt_of_le hh.2 (min_le_right _ _)
          simp only [show ¬ (-1 + h ≤ -1) by linarith, show -1 + h < 0 by linarith, ↓reduceIte, qPoly1]
          have hval : h⁻¹ * (-(-30 * (-(-1 + h)) ^ 2 * (1 - -(-1 + h)) ^ 2)) =
              30 * (1 - h) ^ 2 * h := by
            field_simp [ne_of_gt hle]; ring
          rw [hval, abs_of_nonneg (by positivity)]
          have h1 : (1 - h) ^ 2 ≤ 1 := by nlinarith
          nlinarith
    · have hgt_m1 : -1 < t := lt_of_le_of_ne hneg1 (Ne.symm heqm1)
      by_cases hlt0 : t < 0
      · have hev : bump1 =ᶠ[𝓝 t] fun x => -qPoly1 (-x) := by
          filter_upwards [Ioo_mem_nhds hgt_m1 hlt0] with x hx
          simp [bump1, not_le.mpr hx.1, hx.2]
        have hb2 : bump2 t = qPoly2 (-t) := by
          have habs : |t| = -t := abs_of_neg hlt0
          have hmem : |t| < 1 := by rw [habs]; linarith
          unfold bump2; rw [if_pos hmem, habs]
        rw [hb2]
        have hd := ((hasDerivAt_qPoly1 (-t)).comp t (hasDerivAt_neg t)).neg
        simpa using hd.congr_of_eventuallyEq hev
      · push Not at hlt0
        by_cases heq0 : t = 0
        · subst heq0
          have hb2 : bump2 0 = 0 := by simp [bump2, qPoly2]
          rw [hb2, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
          intro ε hε
          refine Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds
            (Ioo_mem_nhds (a := -min 1 (ε / 120)) (b := min 1 (ε / 120))
              (neg_lt_zero.mpr (by positivity)) (by positivity))) ?_
          intro h hh
          by_cases hh0 : h = 0
          · simp [hh0, hε]
          · have habs_lt1 : |h| < 1 := abs_lt.mpr
              ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hh.1,
               lt_of_lt_of_le hh.2 (min_le_left _ _)⟩
            have habs_eps : |h| < ε / 120 := abs_lt.mpr
              ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hh.1,
               lt_of_lt_of_le hh.2 (min_le_right _ _)⟩
            simp only [zero_add, bump1, show ¬ (0 : ℝ) ≤ -1 by norm_num, lt_self_iff_false,
              zero_lt_one, ↓reduceIte, qPoly1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, mul_zero, sub_zero, Real.dist_eq, smul_eq_mul]
            by_cases hlt : h < 0
            · simp only [show ¬ h ≤ -1 by linarith [abs_lt.mp habs_lt1], hlt, ↓reduceIte]
              set u := -h
              have hu0 : 0 < u := by linarith
              have hu1 : u < 1 := by linarith [abs_lt.mp habs_lt1]
              have hu_eps : u < ε / 120 := by linarith [abs_lt.mp habs_eps]
              have hval : h⁻¹ * (-(-30 * u ^ 2 * (1 - u) ^ 2) - 0 * 1 ^ 2) = -(30 * u * (1 - u) ^ 2) := by
                have hh_eq : h = -u := by ring
                rw [hh_eq]; field_simp [ne_of_gt hu0]; ring
              rw [hval, abs_neg, abs_of_nonneg (by positivity)]
              have h1 : (1 - u) ^ 2 ≤ 1 := by nlinarith
              nlinarith
            · push Not at hlt
              have hpos : 0 < h := lt_of_le_of_ne hlt (Ne.symm hh0)
              have hlt1 : h < 1 := (abs_lt.mp habs_lt1).2
              have hlt_eps : h < ε / 120 := (abs_lt.mp habs_eps).2
              simp only [show ¬ h ≤ -1 by linarith, show ¬ h < 0 by linarith, hlt1, ↓reduceIte]
              have hval : h⁻¹ * (-30 * h ^ 2 * (1 - h) ^ 2 - 0 * 1 ^ 2) = -(30 * h * (1 - h) ^ 2) := by
                field_simp [ne_of_gt hpos]; ring
              rw [hval, abs_neg, abs_of_nonneg (by positivity)]
              have h1 : (1 - h) ^ 2 ≤ 1 := by nlinarith
              nlinarith
        · have hgt0 : 0 < t := lt_of_le_of_ne hlt0 (Ne.symm heq0)
          by_cases hlt1 : t < 1
          · have hev : bump1 =ᶠ[𝓝 t] qPoly1 := by
              filter_upwards [Ioo_mem_nhds hgt0 hlt1] with x hx
              simp [bump1, show ¬ x ≤ -1 by linarith [hx.1], show ¬ x < 0 by linarith [hx.1], hx.2]
            have hb2 : bump2 t = qPoly2 t := by
              have habs : |t| = t := abs_of_pos hgt0
              simp [bump2, habs, hlt1]
            rw [hb2]
            exact (hasDerivAt_qPoly1 t).congr_of_eventuallyEq hev
          · push Not at hlt1
            by_cases heq1 : t = 1
            · subst heq1
              have hb2 : bump2 1 = 0 := by simp [bump2]
              rw [hb2, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
              intro ε hε
              refine Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds
                (Ioo_mem_nhds (a := -min 1 (ε / 120)) (b := min 1 (ε / 120))
                  (neg_lt_zero.mpr (by positivity)) (by positivity))) ?_
              intro h hh
              by_cases hh0 : h = 0
              · simp [hh0, hε]
              · simp only [bump1, show ¬ (1 : ℝ) ≤ -1 by norm_num, show ¬ (1 : ℝ) < 0 by norm_num,
                  lt_self_iff_false, ↓reduceIte, sub_zero, Real.dist_eq, smul_eq_mul]
                by_cases hge : 0 ≤ h
                · simp [show ¬ 1 + h ≤ -1 by linarith, show ¬ 1 + h < 0 by linarith,
                    show ¬ 1 + h < 1 by linarith, hε]
                · push Not at hge
                  have hgt_m1 : -1 < h := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hh.1
                  have hgt_eps : -(ε / 120) < h := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hh.1
                  simp only [show ¬ 1 + h ≤ -1 by linarith, show ¬ 1 + h < 0 by linarith,
                    show 1 + h < 1 by linarith, ↓reduceIte, qPoly1]
                  set u := -h
                  have hu0 : 0 < u := by linarith
                  have hu1 : u < 1 := by linarith
                  have hu_eps : u < ε / 120 := by linarith
                  have hval : h⁻¹ * (-30 * (1 + h) ^ 2 * (1 - (1 + h)) ^ 2) =
                      30 * (1 - u) ^ 2 * u := by
                    have hh_eq : h = -u := by ring
                    rw [hh_eq]; field_simp [ne_of_gt hu0]; ring
                  rw [hval, abs_of_nonneg (by positivity)]
                  have h1 : (1 - u) ^ 2 ≤ 1 := by nlinarith
                  nlinarith
            · have hgt1 : 1 < t := lt_of_le_of_ne hlt1 (Ne.symm heq1)
              have hev : bump1 =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
                filter_upwards [lt_mem_nhds hgt1] with x hx
                simp [bump1, show ¬ x ≤ -1 by linarith, show ¬ x < 0 by linarith, show ¬ x < 1 by linarith]
              have hb2 : bump2 t = 0 := by
                have : ¬ |t| < 1 := by rw [abs_of_pos (by linarith)]; linarith
                simp [bump2, this]
              rw [hb2]
              exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_bump2 : Continuous bump2 := by
  have heq : bump2 = fun t => qPoly2 (min |t| 1) := by
    funext t
    unfold bump2
    by_cases h : |t| < 1
    · simp [h, le_of_lt h]
    · push Not at h
      simp [show ¬ |t| < 1 by linarith, min_eq_right h, qPoly2]
  rw [heq]
  unfold qPoly2
  have hmin : Continuous (fun t : ℝ => min |t| 1) := continuous_abs.min continuous_const
  fun_prop

private lemma contDiff_bump : ContDiff ℝ 2 bump := by
  refine (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr ⟨fun t => (hasDerivAt_bump t).differentiableAt, by simp, ?_⟩
  have hd1 : deriv bump = bump1 := funext (fun t => (hasDerivAt_bump t).deriv)
  rw [hd1]
  refine (contDiff_succ_iff_deriv (n := (0 : ℕ))).mpr ⟨fun t => (hasDerivAt_bump1 t).differentiableAt, by simp, ?_⟩
  have hd2 : deriv bump1 = bump2 := funext (fun t => (hasDerivAt_bump1 t).deriv)
  rw [hd2]
  exact contDiff_zero.mpr continuous_bump2

private lemma bump_zero : bump 0 = 1 := by
  simp [bump, qPoly]

private lemma abs_bump2_le (t : ℝ) : |bump2 t| ≤ 60 := by
  unfold bump2
  split_ifs with h
  · unfold qPoly2
    have h0 : 0 ≤ |t| := abs_nonneg t
    have h1 : 0 ≤ 1 - |t| := by linarith
    have h2 : |1 - 2 * (|t|)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_mul, abs_mul, abs_of_neg (by norm_num : (-60 : ℝ) < 0), abs_abs,
      abs_of_nonneg h1]
    have hp : |t| * (1 - |t|) ≤ 1 := by nlinarith
    nlinarith [abs_nonneg (1 - 2 * (|t|))]
  · norm_num

private lemma hasCompactSupport_bump_scale {z₀ L : ℝ} (hL : 0 < L) :
    HasCompactSupport (fun z => bump ((z - z₀) / L)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := z₀ - L) (b := z₀ + L)) ?_
  intro z hz
  rw [Function.mem_support] at hz
  by_contra hnot
  have hge : 1 ≤ |(z - z₀) / L| := by
    rw [abs_div, abs_of_pos hL, one_le_div hL]
    simp only [mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have : bump ((z - z₀) / L) = 0 := by
    unfold bump
    simp [not_lt.mpr hge]
  exact hz this

/-! ### 4. Proof of Part 1: Sharp Resonance Obstruction at `κ = κ_*` -/

private theorem resonance_obstruction
    (a k D : ℝ) (x₀ : R2) (z₀ : ℝ)
    (ha : 0 < a) (hk : 0 < k) (hD : 0 < D) (_hx₀ : x₀ ∈ disk a)
    (ψ : R2 → ℝ → ℝ)
    (hG : IsRobinCylinderGreen a k D (resonantRobinLength a k) x₀ z₀ ψ) :
    ¬ HasBoundedCrossSectionL1 a ψ := by
  rintro ⟨B, hB⟩
  set v : R2 → ℝ := besselMode k
  have hvC2 : ContDiff ℝ 2 v := contDiff_besselMode k
  have hvBC : ∀ x ∈ boundaryCircle a, v x - resonantRobinLength a k * outwardNormalDeriv a v x = 0 :=
    fun x hx => besselMode_robin_bc ha hk hx
  have hvLap : ∀ x : R2, laplacian2D v x - k ^ 2 * v x = 0 := by
    intro x
    linarith [laplacian2D_besselMode k x]
  have hv_le : ∀ x ∈ disk a, |v x| ≤ besselI0 (k * a) := by
    intro x hx
    dsimp only [v]
    rw [besselMode_eq_besselI0]
    have hnx : ‖x‖ < a := by simpa [disk, Metric.mem_ball, dist_zero_right] using hx
    have hpos : 0 ≤ besselI0 (k * ‖x‖) := le_trans (by norm_num) (one_le_besselI0 _)
    rw [abs_of_nonneg hpos]
    exact besselI0_mono (mul_nonneg (le_of_lt hk) (norm_nonneg x))
      (mul_le_mul_of_nonneg_left (le_of_lt hnx) (le_of_lt hk))
  have hB0 : 0 ≤ B := by
    have h1 := (hB 0).2
    have h2 : 0 ≤ ∫ x in disk a, |ψ x 0| := setIntegral_nonneg measurableSet_ball (fun x _ => abs_nonneg _)
    linarith
  set CF : ℝ := besselI0 (k * a) * B
  have hCF0 : 0 ≤ CF := mul_nonneg (le_trans (by norm_num) (one_le_besselI0 _)) hB0
  set F : ℝ → ℝ := fun z => ∫ x in disk a, ψ x z * v x
  have hF_bound : ∀ z : ℝ, |F z| ≤ CF := by
    intro z
    have h1 : |∫ x in disk a, ψ x z * v x| ≤ ∫ x in disk a, |ψ x z * v x| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => ψ x z * v x)
    have h2 : ∫ x in disk a, |ψ x z * v x| ≤ ∫ x in disk a, besselI0 (k * a) * |ψ x z| := by
      apply setIntegral_mono_on
      · have hint_abs : IntegrableOn (fun x => |ψ x z|) (disk a) volume := (hB z).1.norm
        apply Integrable.mono' (hint_abs.const_mul (besselI0 (k * a)))
        · exact ((hB z).1.aestronglyMeasurable.mul hvC2.continuous.aestronglyMeasurable).norm
        · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          rw [Real.norm_eq_abs, abs_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hv_le x hx) (abs_nonneg _)
      · exact (hB z).1.norm.const_mul (besselI0 (k * a))
      · exact measurableSet_ball
      · intro x hx
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hv_le x hx) (abs_nonneg _)
    have h3 : ∫ x in disk a, besselI0 (k * a) * |ψ x z| = besselI0 (k * a) * ∫ x in disk a, |ψ x z| :=
      integral_const_mul _ _
    have h4 : besselI0 (k * a) * ∫ x in disk a, |ψ x z| ≤ CF :=
      mul_le_mul_of_nonneg_left (hB z).2 (le_trans (by norm_num) (one_le_besselI0 _))
    linarith
  set q : ℝ := v x₀ / D
  have hq : 0 < q := by
    have hvx₀ : 1 ≤ v x₀ := by dsimp only [v]; rw [besselMode_eq_besselI0]; exact one_le_besselI0 _
    exact div_pos (by linarith) hD
  set L : ℝ := (120 * CF + 1) / q
  have hL : 0 < L := div_pos (by linarith) hq
  set η : ℝ → ℝ := fun z => bump ((z - z₀) / L)
  have hηC2 : ContDiff ℝ 2 η := by
    have hlin : ContDiff ℝ 2 (fun z : ℝ => (z - z₀) / L) :=
      (contDiff_id.sub contDiff_const).div_const L
    exact contDiff_bump.comp hlin
  have hηCS : HasCompactSupport η := hasCompactSupport_bump_scale hL
  have hη1 : ∀ z : ℝ, HasDerivAt η (bump1 ((z - z₀) / L) / L) z := by
    intro z
    have hlin : HasDerivAt (fun x : ℝ => (x - z₀) / L) (1 / L) z := by
      simpa using ((hasDerivAt_id z).sub_const z₀).div_const L
    have h1 := (hasDerivAt_bump ((z - z₀) / L)).comp z hlin
    change HasDerivAt η (bump1 ((z - z₀) / L) * (1 / L)) z at h1
    exact h1.congr_deriv (by ring)
  have hη2 : ∀ z : ℝ, deriv (deriv η) z = bump2 ((z - z₀) / L) / L ^ 2 := by
    intro z
    have hd1 : deriv η = fun x => bump1 ((x - z₀) / L) / L :=
      funext (fun x => (hη1 x).deriv)
    rw [hd1]
    have hlin : HasDerivAt (fun x : ℝ => (x - z₀) / L) (1 / L) z := by
      simpa using ((hasDerivAt_id z).sub_const z₀).div_const L
    have hd2 := ((hasDerivAt_bump1 ((z - z₀) / L)).comp z hlin).div_const L
    change HasDerivAt (fun x => bump1 ((x - z₀) / L) / L) _ z at hd2
    rw [hd2.deriv]
    field_simp [ne_of_gt hL]
  obtain ⟨_, _, hint, heq⟩ := hG v η hvC2 hvBC hηC2 hηCS
  have hzero_term : ∀ z : ℝ,
      (∫ x in disk a, ψ x z * (laplacian2D v x - k ^ 2 * v x)) * η z +
      (∫ x in disk a, ψ x z * v x) * deriv (deriv η) z =
      F z * (bump2 ((z - z₀) / L) / L ^ 2) := by
    intro z
    have h0 : (fun x => ψ x z * (laplacian2D v x - k ^ 2 * v x)) = fun _ => 0 := by
      funext x; rw [hvLap x, mul_zero]
    rw [h0, integral_zero, zero_mul, zero_add, hη2 z]
  have hfun_eq :
      (fun z : ℝ =>
        (∫ x in disk a, ψ x z * (laplacian2D v x - k ^ 2 * v x)) * η z +
        (∫ x in disk a, ψ x z * v x) * deriv (deriv η) z) =
      fun z : ℝ => F z * (bump2 ((z - z₀) / L) / L ^ 2) := funext hzero_term
  rw [hfun_eq] at hint heq
  have hηz₀ : η z₀ = 1 := by simp [η, bump_zero]
  rw [hηz₀, mul_one] at heq
  have hsupp_zero : ∀ z ∈ (Icc (z₀ - L) (z₀ + L))ᶜ, F z * (bump2 ((z - z₀) / L) / L ^ 2) = 0 := by
    intro z hz
    have hge : 1 ≤ |(z - z₀) / L| := by
      rw [abs_div, abs_of_pos hL, one_le_div hL]
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hz
      rcases hz with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hb2 : bump2 ((z - z₀) / L) = 0 := by
      unfold bump2; simp [not_lt.mpr hge]
    rw [hb2, zero_div, mul_zero]
  have hset_eq :
      ∫ z : ℝ, F z * (bump2 ((z - z₀) / L) / L ^ 2) =
      ∫ z in Icc (z₀ - L) (z₀ + L), F z * (bump2 ((z - z₀) / L) / L ^ 2) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_zero).symm
  have hq_eq : q = |∫ z in Icc (z₀ - L) (z₀ + L), F z * (bump2 ((z - z₀) / L) / L ^ 2)| := by
    rw [← hset_eq, heq, neg_mul, abs_neg]
    have hrew : 1 / D * v x₀ = q := by dsimp [q]; ring
    rw [hrew, abs_of_pos hq]
  have hbound_int :
      |∫ z in Icc (z₀ - L) (z₀ + L), F z * (bump2 ((z - z₀) / L) / L ^ 2)| ≤
      ∫ z in Icc (z₀ - L) (z₀ + L), CF * (60 / L ^ 2) := by
    have h1 : |∫ z in Icc (z₀ - L) (z₀ + L), F z * (bump2 ((z - z₀) / L) / L ^ 2)| ≤
        ∫ z in Icc (z₀ - L) (z₀ + L), |F z * (bump2 ((z - z₀) / L) / L ^ 2)| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Icc (z₀ - L) (z₀ + L)))
          (fun z => F z * (bump2 ((z - z₀) / L) / L ^ 2))
    have h2 : ∫ z in Icc (z₀ - L) (z₀ + L), |F z * (bump2 ((z - z₀) / L) / L ^ 2)| ≤
        ∫ z in Icc (z₀ - L) (z₀ + L), CF * (60 / L ^ 2) := by
      apply setIntegral_mono_on
      · exact hint.integrableOn.norm
      · exact integrableOn_const (by simp)
      · exact measurableSet_Icc
      · intro z _
        rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hL)]
        exact mul_le_mul (hF_bound z)
          (div_le_div_of_nonneg_right (abs_bump2_le _) (le_of_lt (sq_pos_of_pos hL)))
          (div_nonneg (abs_nonneg _) (le_of_lt (sq_pos_of_pos hL))) hCF0
    linarith
  have hconst_int :
      ∫ z in Icc (z₀ - L) (z₀ + L), CF * (60 / L ^ 2) = 120 * CF / L := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    have hlen : (z₀ + L) - (z₀ - L) = 2 * L := by ring
    rw [hlen]
    field_simp [ne_of_gt hL]
    ring
  have hcontr : q ≤ 120 * CF / L := by linarith
  have hqL : q * L = 120 * CF + 1 := by
    dsimp [L]
    field_simp [ne_of_gt hq]
  have hmul : q * L ≤ 120 * CF := by
    have := mul_le_mul_of_nonneg_right hcontr (le_of_lt hL)
    have hdiv : 120 * CF / L * L = 120 * CF := div_mul_cancel₀ _ (ne_of_gt hL)
    linarith
  linarith

/-! ### 5. Proof of Part 2: Exact Decaying Axial Green's Function for `k² + λ > 0` -/

private theorem axial_green_theorem
    (k D lam z₀ : ℝ) (_hk : 0 < k) (hD : 0 < D) (hpos : 0 < k ^ 2 + lam) :
    let G := axialGreen k D lam z₀
    Continuous G ∧
    (∀ z : ℝ, 0 < G z) ∧
    Tendsto G atTop (nhds 0) ∧
    Tendsto G atBot (nhds 0) ∧
    ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η →
      Integrable (fun z : ℝ => G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z)) volume ∧
      ∫ z : ℝ, G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z) = -(1 / D) * η z₀ := by
  intro G
  set γ : ℝ := Real.sqrt (k ^ 2 + lam)
  have hγ : 0 < γ := Real.sqrt_pos.mpr hpos
  have hγsq : γ ^ 2 = k ^ 2 + lam := Real.sq_sqrt (le_of_lt hpos)
  have hden : 0 < 2 * D * γ := by positivity
  have hG_cont : Continuous G := by
    unfold G axialGreen
    have h1 : Continuous (fun z : ℝ => -γ * |z - z₀|) :=
      continuous_const.mul (continuous_id.sub continuous_const).abs
    exact (Real.continuous_exp.comp h1).div_const (2 * D * γ)
  have hG_pos : ∀ z : ℝ, 0 < G z := by
    intro z
    exact div_pos (Real.exp_pos _) hden
  have hG_top : Tendsto G atTop (nhds 0) := by
    unfold G axialGreen
    have hsub : Tendsto (fun z : ℝ => z - z₀) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have habs : Tendsto (fun z : ℝ => |z - z₀|) atTop atTop :=
      (tendsto_abs_atTop_atTop).comp hsub
    have hneg : Tendsto (fun z : ℝ => -γ * |z - z₀|) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) habs
    have hexp : Tendsto (fun z : ℝ => Real.exp (-γ * |z - z₀|)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using hexp.div_const (2 * D * γ)
  have hG_bot : Tendsto G atBot (nhds 0) := by
    unfold G axialGreen
    have hsub : Tendsto (fun z : ℝ => z - z₀) atBot atBot :=
      tendsto_id.atBot_add tendsto_const_nhds
    have habs : Tendsto (fun z : ℝ => |z - z₀|) atBot atTop :=
      (tendsto_abs_atBot_atTop).comp hsub
    have hneg : Tendsto (fun z : ℝ => -γ * |z - z₀|) atBot atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) habs
    have hexp : Tendsto (fun z : ℝ => Real.exp (-γ * |z - z₀|)) atBot (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using hexp.div_const (2 * D * γ)
  refine ⟨hG_cont, hG_pos, hG_top, hG_bot, ?_⟩
  intro η hηC2 hηCS
  have hη1 := (contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hηC2
  have hη_diff : Differentiable ℝ η := hη1.1
  have hdη_diff : Differentiable ℝ (deriv η) := hη1.2.2.differentiable (by decide)
  have hddη_cont : Continuous (deriv (deriv η)) :=
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hη1.2.2).2.2.continuous
  have h_integrand_cont : Continuous (fun z : ℝ => G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z)) :=
    hG_cont.mul (hddη_cont.sub (continuous_const.mul hη_diff.continuous))
  have hCS_d : HasCompactSupport (deriv η) := hηCS.deriv
  have hCS_dd : HasCompactSupport (deriv (deriv η)) := hCS_d.deriv
  have hCS_int : HasCompactSupport (fun z : ℝ => G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z)) :=
    (hCS_dd.sub (hηCS.mul_left)).mul_left
  have hint : Integrable (fun z : ℝ => G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z)) volume :=
    h_integrand_cont.integrable_of_hasCompactSupport hCS_int
  refine ⟨hint, ?_⟩
  -- Choose `R > 0` such that `tsupport η ⊆ Ioo (z₀ - R) (z₀ + R)`.
  have hbdd : Bornology.IsBounded (tsupport η) := hηCS.isBounded
  rcases hbdd.subset_closedBall z₀ with ⟨R₀, hR₀⟩
  set R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by positivity
  have hη_out : ∀ z : ℝ, R ≤ |z - z₀| → η z = 0 := by
    intro z hz
    by_contra hne
    have hmem : z ∈ tsupport η := subset_tsupport η hne
    have hdist : dist z z₀ ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hmem)
    rw [Real.dist_eq] at hdist
    have : R₀ < R := lt_of_le_of_lt (le_max_left R₀ 0) (by linarith)
    linarith
  have hdη_out : ∀ z : ℝ, R ≤ |z - z₀| → deriv η z = 0 := by
    intro z hz
    have hnot : z ∉ tsupport (deriv η) := by
      intro hmem
      have hmem' : z ∈ tsupport η := tsupport_deriv_subset hmem
      have hdist : dist z z₀ ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hmem')
      rw [Real.dist_eq] at hdist
      have : R₀ < R := lt_of_le_of_lt (le_max_left R₀ 0) (by linarith)
      linarith
    exact image_eq_zero_of_notMem_tsupport hnot
  have hddη_out : ∀ z : ℝ, R ≤ |z - z₀| → deriv (deriv η) z = 0 := by
    intro z hz
    have hnot : z ∉ tsupport (deriv (deriv η)) := by
      intro hmem
      have hmem' : z ∈ tsupport η :=
        tsupport_deriv_subset (tsupport_deriv_subset hmem)
      have hdist : dist z z₀ ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hmem')
      rw [Real.dist_eq] at hdist
      have : R₀ < R := lt_of_le_of_lt (le_max_left R₀ 0) (by linarith)
      linarith
    exact image_eq_zero_of_notMem_tsupport hnot
  have hsupp_Ioc : ∀ z ∈ (Ioc (z₀ - R) (z₀ + R))ᶜ,
      G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z) = 0 := by
    intro z hz
    have hge : R ≤ |z - z₀| := by
      simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hz
      rcases hz with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [hη_out z hge, hddη_out z hge, mul_zero, sub_zero, mul_zero]
  have hfull_eq :
      ∫ z : ℝ, G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z) =
      ∫ z in (z₀ - R)..(z₀ + R), G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_Ioc).symm
  rw [hfull_eq]
  have hsplit :
      ∫ z in (z₀ - R)..(z₀ + R), G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z) =
      (∫ z in (z₀ - R)..z₀, G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z)) +
      (∫ z in z₀..(z₀ + R), G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h_integrand_cont.intervalIntegrable _ _) (h_integrand_cont.intervalIntegrable _ _)).symm
  rw [hsplit]
  -- Left half `[z₀ - R, z₀]`: `G(z) = exp(γ (z - z₀)) / (2 D γ)`
  set gL : ℝ → ℝ := fun z => Real.exp (γ * (z - z₀)) / (2 * D * γ)
  have hgL_eq : ∀ z ∈ uIcc (z₀ - R) z₀, G z = gL z := by
    intro z hz
    rw [uIcc_of_le (by linarith)] at hz
    unfold G axialGreen gL
    rw [abs_of_nonpos (by linarith [hz.2])]
    congr 2; ring
  have hgL_deriv : ∀ z : ℝ, HasDerivAt gL (γ * gL z) z := by
    intro z
    have h1 : HasDerivAt (fun x : ℝ => γ * (x - z₀)) γ z := by
      simpa using ((hasDerivAt_id z).sub_const z₀).const_mul γ
    have h2 := (Real.hasDerivAt_exp (γ * (z - z₀))).comp z h1
    have h3 := h2.div_const (2 * D * γ)
    exact h3.congr_deriv (by dsimp only [gL]; ring)
  set fL : ℝ → ℝ := fun z => gL z * deriv η z - (γ * gL z) * η z
  have hfL_deriv : ∀ z : ℝ, HasDerivAt fL (gL z * (deriv (deriv η) z - (k ^ 2 + lam) * η z)) z := by
    intro z
    have h1 := (hgL_deriv z).mul (hdη_diff z).hasDerivAt
    have h2 := ((hgL_deriv z).const_mul γ).mul (hη_diff z).hasDerivAt
    exact (h1.sub h2).congr_deriv (by rw [← hγsq]; ring)
  have hleft :
      ∫ z in (z₀ - R)..z₀, G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z) =
      fL z₀ - fL (z₀ - R) := by
    have hcongr :
        ∫ z in (z₀ - R)..z₀, G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z) =
        ∫ z in (z₀ - R)..z₀, gL z * (deriv (deriv η) z - (k ^ 2 + lam) * η z) := by
      apply intervalIntegral.integral_congr
      intro z hz
      dsimp only
      rw [hgL_eq z hz]
    rw [hcongr]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hfL_deriv z)
    have hgL_cont : Continuous gL :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).div_const _
    exact (hgL_cont.mul (hddη_cont.sub (continuous_const.mul hη_diff.continuous))).intervalIntegrable _ _
  -- Right half `[z₀, z₀ + R]`: `G(z) = exp(-γ (z - z₀)) / (2 D γ)`
  set gR : ℝ → ℝ := fun z => Real.exp (-γ * (z - z₀)) / (2 * D * γ)
  have hgR_eq : ∀ z ∈ uIcc z₀ (z₀ + R), G z = gR z := by
    intro z hz
    rw [uIcc_of_le (by linarith)] at hz
    unfold G axialGreen gR
    rw [abs_of_nonneg (by linarith [hz.1])]
  have hgR_deriv : ∀ z : ℝ, HasDerivAt gR (-γ * gR z) z := by
    intro z
    have h1 : HasDerivAt (fun x : ℝ => -γ * (x - z₀)) (-γ) z := by
      simpa using ((hasDerivAt_id z).sub_const z₀).const_mul (-γ)
    have h2 := (Real.hasDerivAt_exp (-γ * (z - z₀))).comp z h1
    have h3 := h2.div_const (2 * D * γ)
    exact h3.congr_deriv (by dsimp only [gR]; ring)
  set fR : ℝ → ℝ := fun z => gR z * deriv η z + (γ * gR z) * η z
  have hfR_deriv : ∀ z : ℝ, HasDerivAt fR (gR z * (deriv (deriv η) z - (k ^ 2 + lam) * η z)) z := by
    intro z
    have h1 := (hgR_deriv z).mul (hdη_diff z).hasDerivAt
    have h2 := ((hgR_deriv z).const_mul γ).mul (hη_diff z).hasDerivAt
    exact (h1.add h2).congr_deriv (by rw [← hγsq]; ring)
  have hright :
      ∫ z in z₀..(z₀ + R), G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z) =
      fR (z₀ + R) - fR z₀ := by
    have hcongr :
        ∫ z in z₀..(z₀ + R), G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z) =
        ∫ z in z₀..(z₀ + R), gR z * (deriv (deriv η) z - (k ^ 2 + lam) * η z) := by
      apply intervalIntegral.integral_congr
      intro z hz
      dsimp only
      rw [hgR_eq z hz]
    rw [hcongr]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hfR_deriv z)
    have hgR_cont : Continuous gR :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).div_const _
    exact (hgR_cont.mul (hddη_cont.sub (continuous_const.mul hη_diff.continuous))).intervalIntegrable _ _
  rw [hleft, hright]
  have hfL_end : fL (z₀ - R) = 0 := by
    have hge : R ≤ |(z₀ - R) - z₀| := by
      have : (z₀ - R) - z₀ = -R := by ring
      rw [this, abs_neg, abs_of_pos hR]
    simp [fL, hη_out (z₀ - R) hge, hdη_out (z₀ - R) hge]
  have hfR_end : fR (z₀ + R) = 0 := by
    have hge : R ≤ |(z₀ + R) - z₀| := by
      have : (z₀ + R) - z₀ = R := by ring
      rw [this, abs_of_pos hR]
    simp [fR, hη_out (z₀ + R) hge, hdη_out (z₀ + R) hge]
  rw [hfL_end, hfR_end]
  have hgL0 : gL z₀ = 1 / (2 * D * γ) := by simp [gL]
  have hgR0 : gR z₀ = 1 / (2 * D * γ) := by simp [gR]
  dsimp only [fL, fR]
  rw [hgL0, hgR0]
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  field_simp [hD_ne, hγ_ne]
  ring

theorem main : type_of% @OMA.S_mo_138830.main := by
  refine ⟨?_, ?_⟩
  · intro a k D x₀ z₀ ha hk hD hx₀ ψ hG
    exact resonance_obstruction a k D x₀ z₀ ha hk hD hx₀ ψ hG
  · intro k D lam z₀ hk hD hpos
    exact axial_green_theorem k D lam z₀ hk hD hpos

end OMA.P_mo_138830

theorem OMA.solution : type_of% @OMA.S_mo_138830.main :=
  OMA.P_mo_138830.main
