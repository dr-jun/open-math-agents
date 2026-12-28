import OMAStatements.S_mo_279602_c2

namespace OMA.P_mo_279602_c2

open Complex Real Filter Topology MeasureTheory intervalIntegral
open scoped Real

private lemma log_ratio_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log (1 + t) - Real.log (1 - t) := by
  let h : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt h (2 * x ^ 2 / (1 - x ^ 2)) x := by
    intro x ⟨hx0, hx1⟩
    have h1 : (1 : ℝ) + x ≠ 0 := by linarith
    have h2 : (1 : ℝ) - x ≠ 0 := by linarith
    have h3 : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have h := ((hasDerivAt_id x).const_add 1).log h1
      exact h
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
      have h := ((hasDerivAt_id x).const_sub 1).log h2
      exact h
    have hd3 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    have hmul : (1 + x) * (1 - x) = 1 - x ^ 2 := by ring
    field_simp [h1, h2, h3]
    ring
  have hmono : MonotoneOn h (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      positivity
  have h0 : h 0 ≤ h t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  dsimp [h] at h0
  simp at h0
  linarith

private lemma log_ratio_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log (1 + t) - Real.log (1 - t) ≤ 2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) := by
  let g : ℝ → ℝ := fun x =>
    Real.log (1 + x) - Real.log (1 - x) - 2 * x - 2 * x ^ 3 / (3 * (1 - x ^ 2))
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g (-4 * x ^ 4 / (3 * (1 - x ^ 2) ^ 2)) x := by
    intro x ⟨hx0, hx1⟩
    have h1 : (1 : ℝ) + x ≠ 0 := by linarith
    have h2 : (1 : ℝ) - x ≠ 0 := by linarith
    have h3 : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add 1).log h1
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x :=
      ((hasDerivAt_id x).const_sub 1).log h2
    have hd3 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hd4n : HasDerivAt (fun y : ℝ => 2 * y ^ 3) (6 * x ^ 2) x :=
      ((hasDerivAt_pow 3 x).const_mul (2 : ℝ)).congr_deriv (by norm_num; ring)
    have hd4d : HasDerivAt (fun y : ℝ => 3 * (1 - y ^ 2)) (-6 * x) x :=
      ((((hasDerivAt_pow 2 x).const_sub 1).const_mul (3 : ℝ))).congr_deriv (by norm_num; ring)
    have hd4 : HasDerivAt (fun y : ℝ => 2 * y ^ 3 / (3 * (1 - y ^ 2)))
        ((6 * x ^ 2 * (3 * (1 - x ^ 2)) - 2 * x ^ 3 * (-6 * x)) / (3 * (1 - x ^ 2)) ^ 2) x :=
      hd4n.div hd4d (by
        have : 0 < 1 - x ^ 2 := by nlinarith
        linarith)
    refine (((hd1.sub hd2).sub hd3).sub hd4).congr_deriv ?_
    field_simp [h1, h2, h3]
    ring
  have hanti : AntitoneOn g (Set.Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have : 0 < 3 * (1 - x ^ 2) ^ 2 := by
        have : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
        positivity
      have hnum : -4 * x ^ 4 ≤ 0 := by linarith [pow_nonneg hx'.1 4]
      exact div_nonpos_of_nonpos_of_nonneg hnum this.le
  have h0 : g t ≤ g 0 := hanti ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  dsimp [g] at h0
  simp at h0
  linarith

private noncomputable def hDiff (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2)

private lemma hDiff_sub_succ (n : ℕ) :
    hDiff n - hDiff (n + 1) =
      (Real.log (1 + 1 / (2 * ((n : ℝ) + 1))) - Real.log (1 - 1 / (2 * ((n : ℝ) + 1)))) -
        1 / ((n : ℝ) + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1) * (1 + 1 / (2 * ((n : ℝ) + 1))) := by
    field_simp
  have h2 : (n : ℝ) + 1 / 2 = ((n : ℝ) + 1) * (1 - 1 / (2 * ((n : ℝ) + 1))) := by
    field_simp; ring
  have ht1 : 0 < 1 + 1 / (2 * ((n : ℝ) + 1)) := by positivity
  have ht2 : 0 < 1 - 1 / (2 * ((n : ℝ) + 1)) := by
    have : 1 / (2 * ((n : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have hlog : Real.log ((n : ℝ) + 1 + 1 / 2) - Real.log ((n : ℝ) + 1 / 2) =
      Real.log (1 + 1 / (2 * ((n : ℝ) + 1))) - Real.log (1 - 1 / (2 * ((n : ℝ) + 1))) := by
    rw [h1, h2, Real.log_mul hn1.ne' ht1.ne', Real.log_mul hn1.ne' ht2.ne']
    ring
  rw [hDiff, hDiff, harmonic_succ, Rat.cast_add, Nat.cast_add, Nat.cast_one]
  push_cast
  simp only [one_div] at hlog ⊢
  linarith

private lemma hDiff_step_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ hDiff n - hDiff (n + 1) ∧
      hDiff n - hDiff (n + 1) ≤
        1 / (12 * (n : ℝ) * ((n : ℝ) + 1)) - 1 / (12 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set t : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    show 1 / (2 * ((n : ℝ) + 1)) < 1
    rw [div_lt_one (by positivity)]; linarith
  rw [hDiff_sub_succ]
  constructor
  · have := log_ratio_lower ht0 ht1
    have h2t : 2 * t = 1 / ((n : ℝ) + 1) := by simp [t]; field_simp
    linarith
  · have hup := log_ratio_upper ht0 ht1
    have h2t : 2 * t = 1 / ((n : ℝ) + 1) := by simp [t]; field_simp
    have hterm : 2 * t ^ 3 / (3 * (1 - t ^ 2)) =
        1 / (12 * ((n : ℝ) + 1) ^ 3 - 3 * ((n : ℝ) + 1)) := by
      simp only [t]
      have hd1 : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
      have hd2 : 12 * ((n : ℝ) + 1) ^ 3 - 3 * ((n : ℝ) + 1) ≠ 0 := by
        have : 0 < ((n : ℝ) + 1) * (12 * ((n : ℝ) + 1) ^ 2 - 3) :=
          mul_pos (by positivity) (by nlinarith)
        linarith
      have hsq : 1 - (1 / (2 * ((n : ℝ) + 1))) ^ 2 =
          (4 * ((n : ℝ) + 1) ^ 2 - 1) / (4 * ((n : ℝ) + 1) ^ 2) := by
        field_simp [hd1]
        ring
      have hfac : 12 * ((n : ℝ) + 1) ^ 3 - 3 * ((n : ℝ) + 1) =
          3 * ((n : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 - 1) := by ring
      rw [hsq, hfac]
      have hd4 : 4 * ((n : ℝ) + 1) ^ 2 - 1 ≠ 0 := by nlinarith
      have hd5 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hd1, hd4, hd5]
      ring
    have htel : 1 / (12 * (n : ℝ) * ((n : ℝ) + 1)) - 1 / (12 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        1 / (6 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      field_simp; ring
    rw [htel]
    have hcomp : 1 / (12 * ((n : ℝ) + 1) ^ 3 - 3 * ((n : ℝ) + 1)) ≤
        1 / (6 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hdiff : (12 * ((n : ℝ) + 1) ^ 3 - 3 * ((n : ℝ) + 1)) -
          6 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) =
          ((n : ℝ) + 1) * (6 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 9) := by ring
      have : 0 ≤ ((n : ℝ) + 1) * (6 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 9) := by positivity
      linarith
    linarith

private lemma tendsto_hDiff :
    Tendsto hDiff atTop (𝓝 Real.eulerMascheroniConstant) := by
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1 / 2) - Real.log (n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_log_comp_add_sub_log (1 / 2)).comp tendsto_natCast_atTop_atTop
  have h3 := h1.sub h2
  simp only [sub_zero] at h3
  exact h3.congr (fun n => by dsimp [hDiff]; ring)

private lemma hDiff_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ hDiff n - Real.eulerMascheroniConstant ∧
      hDiff n - Real.eulerMascheroniConstant ≤ 1 / (12 * (n : ℝ) * ((n : ℝ) + 1)) := by
  let a : ℕ → ℝ := fun k => hDiff (k + 1)
  let b : ℕ → ℝ := fun k => hDiff (k + 1) - 1 / (12 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))
  have ha_anti : Antitone a := antitone_nat_of_succ_le (fun k => by
    have := (hDiff_step_bounds (n := k + 1) (by omega)).1
    dsimp [a]; linarith)
  have hb_mono : Monotone b := monotone_nat_of_le_succ (fun k => by
    have hstep := (hDiff_step_bounds (n := k + 1) (by omega)).2
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((k + 1 : ℕ) : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1 + 1 := by ring
    dsimp [b]
    rw [hcast, ← hcast2]
    linarith)
  have ha_lim : Tendsto a atTop (𝓝 Real.eulerMascheroniConstant) :=
    tendsto_hDiff.comp (tendsto_add_atTop_nat 1)
  have hzero : Tendsto (fun k : ℕ => 1 / (12 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)))
      atTop (𝓝 0) := by
    have hgt : Tendsto (fun k : ℕ => 12 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))
        atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
      push_cast; nlinarith
    exact (tendsto_inv_atTop_zero.comp hgt).congr (fun k => by simp [one_div])
  have hb_lim : Tendsto b atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa [b] using ha_lim.sub hzero
  have hle1 : Real.eulerMascheroniConstant ≤ a (n - 1) := ha_anti.le_of_tendsto ha_lim (n - 1)
  have hle2 : b (n - 1) ≤ Real.eulerMascheroniConstant := hb_mono.ge_of_tendsto hb_lim (n - 1)
  have hidx : n - 1 + 1 = n := Nat.sub_add_cancel hn
  dsimp [a, b] at hle1 hle2
  rw [hidx] at hle1 hle2
  exact ⟨by linarith, by linarith⟩

private noncomputable def eFun (θ : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ) * ((Real.log x + Real.eulerMascheroniConstant : ℝ) : ℂ))

private noncomputable def eDeriv (θ : ℝ) (x : ℝ) : ℂ :=
  Complex.I * (θ : ℂ) / (x : ℂ) * eFun θ x

private noncomputable def eDeriv2 (θ : ℝ) (x : ℝ) : ℂ :=
  Complex.I * (θ : ℂ) * (Complex.I * (θ : ℂ) - 1) / (x : ℂ) ^ 2 * eFun θ x

private noncomputable def FFun (θ : ℝ) (x : ℝ) : ℂ :=
  (x : ℂ) * eFun θ x / (1 + Complex.I * (θ : ℂ))

private lemma one_add_I_mul_ne_zero (θ : ℝ) : (1 : ℂ) + Complex.I * (θ : ℂ) ≠ 0 := by
  intro h
  have := congr_arg Complex.re h
  simp at this

private lemma norm_one_add_I_mul (θ : ℝ) : ‖(1 : ℂ) + Complex.I * (θ : ℂ)‖ = √(1 + θ ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [sq]

private lemma norm_exp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_eFun (θ x : ℝ) : ‖eFun θ x‖ = 1 := by
  dsimp [eFun]
  rw [mul_assoc, ← Complex.ofReal_mul]
  exact norm_exp_I_mul_real _

private lemma norm_exp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h1 : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h1, norm_mul, norm_exp_I_mul_real, one_mul]
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul Complex.I
    exact h1.cexp.congr_deriv (mul_comm _ _)
  have hbd : ∀ t ∈ (Set.univ : Set ℝ), ‖Complex.I * Complex.exp (Complex.I * (t : ℂ))‖ ≤ 1 := by
    intro t _; simp
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
    (f' := fun s : ℝ => Complex.I * Complex.exp (Complex.I * (s : ℂ)))
    (fun t _ => (hd t).hasDerivWithinAt) hbd convex_univ (Set.mem_univ 0) (Set.mem_univ (a - b))
  simpa using this

private lemma hasDerivAt_eFun (θ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (eFun θ) (eDeriv θ x) x := by
  have hlog : HasDerivAt (fun y : ℝ => Real.log y + Real.eulerMascheroniConstant) x⁻¹ x := by
    simpa using (Real.hasDerivAt_log hx.ne').add_const Real.eulerMascheroniConstant
  have hof : HasDerivAt (fun y : ℝ => ((Real.log y + Real.eulerMascheroniConstant : ℝ) : ℂ))
      ((x⁻¹ : ℝ) : ℂ) x := hlog.ofReal_comp
  have hmul : HasDerivAt
      (fun y : ℝ => Complex.I * (θ : ℂ) * ((Real.log y + Real.eulerMascheroniConstant : ℝ) : ℂ))
      (Complex.I * (θ : ℂ) * ((x⁻¹ : ℝ) : ℂ)) x :=
    hof.const_mul (Complex.I * (θ : ℂ))
  refine hmul.cexp.congr_deriv ?_
  change eFun θ x * (Complex.I * (θ : ℂ) * ((x⁻¹ : ℝ) : ℂ)) =
    Complex.I * (θ : ℂ) / (x : ℂ) * eFun θ x
  push_cast
  ring

private lemma hasDerivAt_eDeriv (θ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (eDeriv θ) (eDeriv2 θ x) x := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h1 : HasDerivAt (fun y : ℝ => Complex.I * (θ : ℂ) / (y : ℂ))
      (-(Complex.I * (θ : ℂ) / (x : ℂ) ^ 2)) x := by
    have hinv : HasDerivAt (fun y : ℝ => ((y : ℂ))⁻¹) (-(((x : ℂ) ^ 2)⁻¹)) x := by
      have := (hasDerivAt_inv hx.ne').ofReal_comp
      simpa [neg_div, inv_pow] using this
    simpa [div_eq_mul_inv, neg_div] using hinv.const_mul (Complex.I * (θ : ℂ))
  have h2 := hasDerivAt_eFun θ hx
  refine (h1.mul h2).congr_deriv ?_
  change -(Complex.I * (θ : ℂ) / (x : ℂ) ^ 2) * eFun θ x +
      Complex.I * (θ : ℂ) / (x : ℂ) * (Complex.I * (θ : ℂ) / (x : ℂ) * eFun θ x) =
    Complex.I * (θ : ℂ) * (Complex.I * (θ : ℂ) - 1) / (x : ℂ) ^ 2 * eFun θ x
  field_simp [hxC]
  ring

private lemma hasDerivAt_FFun (θ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (FFun θ) (eFun θ x) x := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hd : (1 : ℂ) + Complex.I * (θ : ℂ) ≠ 0 := one_add_I_mul_ne_zero θ
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h2 := hasDerivAt_eFun θ hx
  refine ((h1.mul h2).div_const (1 + Complex.I * (θ : ℂ))).congr_deriv ?_
  change (1 * eFun θ x + (x : ℂ) * (Complex.I * (θ : ℂ) / (x : ℂ) * eFun θ x)) /
      (1 + Complex.I * (θ : ℂ)) = eFun θ x
  field_simp [hxC, hd]

private lemma norm_eDeriv2_le (θ : ℝ) {x n : ℝ} (hn : 0 < n) (hx : n ≤ x) :
    ‖eDeriv2 θ x‖ ≤ (θ ^ 2 + 1 / 2) / n ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le hn hx
  have hn1 : ‖Complex.I * (θ : ℂ)‖ = |θ| := by simp
  have hn2 : ‖Complex.I * (θ : ℂ) - 1‖ = √(1 + θ ^ 2) := by
    rw [show Complex.I * (θ : ℂ) - 1 = -(1 - Complex.I * (θ : ℂ)) by ring, norm_neg,
      Complex.norm_def, Complex.normSq_apply]
    simp [sq]
  have hnorm : ‖eDeriv2 θ x‖ = |θ| * √(1 + θ ^ 2) / x ^ 2 := by
    dsimp [eDeriv2]
    rw [norm_mul, norm_div, norm_mul, hn1, hn2, norm_eFun, mul_one, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hx0.le]
  rw [hnorm]
  have hamgm : |θ| * √(1 + θ ^ 2) ≤ θ ^ 2 + 1 / 2 := by
    have hsq1 : |θ| ^ 2 = θ ^ 2 := sq_abs θ
    have hsq2 : (√(1 + θ ^ 2)) ^ 2 = 1 + θ ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (|θ| - √(1 + θ ^ 2))]
  calc |θ| * √(1 + θ ^ 2) / x ^ 2
      ≤ (θ ^ 2 + 1 / 2) / x ^ 2 := by gcongr
    _ ≤ (θ ^ 2 + 1 / 2) / n ^ 2 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith

private lemma midpoint_error (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖(FFun θ ((n : ℝ) + 1) - FFun θ (n : ℝ)) - eFun θ ((n : ℝ) + 1 / 2)‖ ≤
      (θ ^ 2 + 1 / 2) / (12 * (n : ℝ) ^ 2) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  set m : ℝ := (n : ℝ) + 1 / 2
  set C : ℝ := (θ ^ 2 + 1 / 2) / (n : ℝ) ^ 2
  have hcont_e : ContinuousOn (eFun θ) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
    fun x hx => (hasDerivAt_eFun θ (lt_of_lt_of_le hnpos hx.1)).continuousAt.continuousWithinAt
  have hint_eq : FFun θ ((n : ℝ) + 1) - FFun θ (n : ℝ) =
      ∫ x in (n : ℝ)..((n : ℝ) + 1), eFun θ x := by
    refine (integral_eq_sub_of_hasDerivAt (f := FFun θ) (f' := eFun θ) ?_ ?_).symm
    · intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact hasDerivAt_FFun θ (lt_of_lt_of_le hnpos hx.1)
    · exact hcont_e.intervalIntegrable_of_Icc (by linarith)
  have hsplit : ∫ x in (n : ℝ)..((n : ℝ) + 1), eFun θ x =
      ∫ t in (0 : ℝ)..(1 / 2), (eFun θ (m + t) + eFun θ (m - t)) := by
    have h1 : ∫ x in (n : ℝ)..((n : ℝ) + 1), eFun θ x =
        (∫ x in (n : ℝ)..m, eFun θ x) + ∫ x in m..((n : ℝ) + 1), eFun θ x := by
      refine (integral_add_adjacent_intervals ?_ ?_).symm
      · exact (hcont_e.mono (Set.Icc_subset_Icc_right (by dsimp [m]; linarith))).intervalIntegrable_of_Icc
          (by dsimp [m]; linarith)
      · exact (hcont_e.mono (Set.Icc_subset_Icc_left (by dsimp [m]; linarith))).intervalIntegrable_of_Icc
          (by dsimp [m]; linarith)
    have hleft : ∫ x in (n : ℝ)..m, eFun θ x = ∫ t in (0 : ℝ)..(1 / 2), eFun θ (m - t) := by
      have := integral_comp_sub_left (fun x => eFun θ x) m (a := (0 : ℝ)) (b := 1 / 2)
      simp only [sub_zero] at this
      have hm : m - 1 / 2 = (n : ℝ) := by dsimp [m]; ring
      rw [hm] at this
      exact this.symm
    have hright : ∫ x in m..((n : ℝ) + 1), eFun θ x = ∫ t in (0 : ℝ)..(1 / 2), eFun θ (m + t) := by
      have := integral_comp_add_left (fun x => eFun θ x) m (a := (0 : ℝ)) (b := 1 / 2)
      simp only [add_zero] at this
      have hm : m + 1 / 2 = (n : ℝ) + 1 := by dsimp [m]; ring
      rw [hm] at this
      exact this.symm
    rw [h1, hleft, hright, add_comm]
    refine (intervalIntegral.integral_add ?_ ?_).symm
    · exact (hcont_e.comp (continuousOn_const.add continuousOn_id)
        (fun t ht => ⟨by dsimp [m]; linarith [ht.1], by dsimp [m]; linarith [ht.2]⟩)).intervalIntegrable_of_Icc
          (by norm_num)
    · exact (hcont_e.comp (continuousOn_const.sub continuousOn_id)
        (fun t ht => ⟨by dsimp [m]; linarith [ht.2], by dsimp [m]; linarith [ht.1]⟩)).intervalIntegrable_of_Icc
          (by norm_num)
  have hconst : eFun θ m = ∫ _t in (0 : ℝ)..(1 / 2), (2 : ℂ) * eFun θ m := by
    rw [intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  rw [hint_eq, hsplit, hconst]
  let φ : ℝ → ℂ := fun t => eFun θ (m + t) + eFun θ (m - t)
  have hφ_int : IntervalIntegrable φ volume 0 (1 / 2) := by
    refine ((hcont_e.comp (continuousOn_const.add continuousOn_id)
        (fun t ht => ⟨by dsimp [m]; linarith [ht.1], by dsimp [m]; linarith [ht.2]⟩)).add
      (hcont_e.comp (continuousOn_const.sub continuousOn_id)
        (fun t ht => ⟨by dsimp [m]; linarith [ht.2], by dsimp [m]; linarith [ht.1]⟩))).intervalIntegrable_of_Icc
          (by norm_num)
  rw [← intervalIntegral.integral_sub hφ_int intervalIntegrable_const]
  have hφ_bd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ‖φ t - (2 : ℂ) * eFun θ m‖ ≤ 2 * C * t ^ 2 := by
    intro t ht
    have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt φ (eDeriv θ (m + s) - eDeriv θ (m - s)) s := by
      intro s hs
      have hpos1 : 0 < m + s := by dsimp [m]; linarith [hs.1]
      have hpos2 : 0 < m - s := by dsimp [m]; linarith [hs.2, ht.2]
      have hd1 : HasDerivAt (fun u : ℝ => eFun θ (m + u)) (eDeriv θ (m + s)) s := by
        have hlin : HasDerivAt (fun u : ℝ => m + u) 1 s := (hasDerivAt_id s).const_add m
        exact ((hasDerivAt_eFun θ hpos1).scomp s hlin).congr_deriv (one_smul ℝ _)
      have hd2 : HasDerivAt (fun u : ℝ => eFun θ (m - u)) (-eDeriv θ (m - s)) s := by
        have hlin : HasDerivAt (fun u : ℝ => m - u) (-1) s := (hasDerivAt_id s).const_sub m
        exact ((hasDerivAt_eFun θ hpos2).scomp s hlin).congr_deriv (neg_one_smul ℝ _)
      exact (hd1.add hd2).congr_deriv (by ring)
    have hφ'_bd : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖eDeriv θ (m + s) - eDeriv θ (m - s)‖ ≤ 2 * C * t := by
      intro s hs
      have hmem1 : m - s ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) :=
        ⟨by dsimp [m]; linarith [hs.2, ht.2], by dsimp [m]; linarith [hs.1]⟩
      have hmem2 : m + s ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) :=
        ⟨by dsimp [m]; linarith [hs.1], by dsimp [m]; linarith [hs.2, ht.2]⟩
      have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := eDeriv θ) (f' := eDeriv2 θ) (s := Set.Icc (n : ℝ) ((n : ℝ) + 1)) (C := C)
        (fun x hx => (hasDerivAt_eDeriv θ (lt_of_lt_of_le hnpos hx.1)).hasDerivWithinAt)
        (fun x hx => norm_eDeriv2_le θ hnpos hx.1)
        (convex_Icc _ _) hmem1 hmem2
      have hlen : ‖(m + s) - (m - s)‖ = 2 * s := by
        rw [show (m + s) - (m - s) = 2 * s by ring, Real.norm_of_nonneg (by linarith [hs.1])]
      rw [hlen] at hlip
      have hC0 : 0 ≤ C := by dsimp [C]; positivity
      nlinarith [hs.2]
    have hlipφ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := fun s => eDeriv θ (m + s) - eDeriv θ (m - s))
      (s := Set.Icc (0 : ℝ) t) (C := 2 * C * t)
      (fun s hs => (hφ_deriv s hs).hasDerivWithinAt)
      hφ'_bd (convex_Icc _ _) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    have hφ0 : φ 0 = (2 : ℂ) * eFun θ m := by dsimp [φ]; rw [add_zero, sub_zero, two_mul]
    rw [hφ0, sub_zero, Real.norm_of_nonneg ht.1] at hlipφ
    nlinarith
  have hnorm_int := norm_integral_le_of_norm_le (μ := volume) (g := fun t : ℝ => 2 * C * t ^ 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (Filter.Eventually.of_forall (fun t ht => hφ_bd t ⟨ht.1.le, ht.2⟩))
    ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 (1 / 2))
  have hcalc : ∫ t in (0 : ℝ)..(1 / 2), 2 * C * t ^ 2 = C / 12 := by
    have : ∫ t in (0 : ℝ)..(1 / 2), 2 * C * t ^ 2 =
        2 * C * ∫ t in (0 : ℝ)..(1 / 2), t ^ 2 := integral_const_mul _ _
    rw [this, integral_pow]
    norm_num
    ring
  rw [hcalc] at hnorm_int
  calc ‖∫ t in (0 : ℝ)..(1 / 2), (φ t - (2 : ℂ) * eFun θ m)‖
      ≤ C / 12 := hnorm_int
    _ = (θ ^ 2 + 1 / 2) / (12 * (n : ℝ) ^ 2) := by dsimp [C]; ring

private lemma sum_inv_mul_succ_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) * ((n : ℝ) + 1)) = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
      ext x; simp; omega]
    rw [Finset.sum_insert (by simp), ih]
    push_cast
    field_simp
    ring

private lemma sum_inv_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h0 : N = 0
    · subst h0; norm_num
    · have hN1 : 1 ≤ N := by omega
      rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
        ext x; simp; omega]
      rw [Finset.sum_insert (by simp)]
      have hih := ih hN1
      have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hstep : 1 / ((N : ℝ) + 1) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := by
        have : 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) = 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
          field_simp; ring
        rw [this]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      push_cast
      linarith

private lemma main_error (θ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ‖OMA.S_mo_279602_c2.S θ N -
      (N : ℂ) * Complex.exp (Complex.I * (θ : ℂ) *
        ((Real.log (N : ℝ) + Real.eulerMascheroniConstant : ℝ) : ℂ)) /
        (1 + Complex.I * (θ : ℂ))‖ ≤ 3 + θ ^ 2 / 4 := by
  have hS : OMA.S_mo_279602_c2.S θ N =
      (∑ n ∈ Finset.Icc 1 N,
        (Complex.exp (Complex.I * (θ : ℂ) * ((harmonic n : ℝ) : ℂ)) - eFun θ ((n : ℝ) + 1 / 2))) +
      (∑ n ∈ Finset.Icc 1 N,
        (eFun θ ((n : ℝ) + 1 / 2) - (FFun θ ((n : ℝ) + 1) - FFun θ (n : ℝ)))) +
      (FFun θ ((N : ℝ) + 1) - FFun θ (N : ℝ)) - FFun θ 1 + FFun θ (N : ℝ) := by
    have htel : ∑ n ∈ Finset.Icc 1 N, (FFun θ ((n : ℝ) + 1) - FFun θ (n : ℝ)) =
        FFun θ ((N : ℝ) + 1) - FFun θ 1 := by
      have := Finset.sum_Ico_sub (fun k : ℕ => FFun θ (k : ℝ)) (show 1 ≤ N + 1 by omega)
      convert this using 1
      · refine Finset.sum_congr (by ext x; simp) (fun k _ => ?_)
        push_cast; rfl
      · push_cast; rfl
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, htel]
    dsimp [OMA.S_mo_279602_c2.S]
    ring
  have hsub : OMA.S_mo_279602_c2.S θ N -
      (N : ℂ) * Complex.exp (Complex.I * (θ : ℂ) *
        ((Real.log (N : ℝ) + Real.eulerMascheroniConstant : ℝ) : ℂ)) /
        (1 + Complex.I * (θ : ℂ)) =
      (∑ n ∈ Finset.Icc 1 N,
        (Complex.exp (Complex.I * (θ : ℂ) * ((harmonic n : ℝ) : ℂ)) - eFun θ ((n : ℝ) + 1 / 2))) +
      (∑ n ∈ Finset.Icc 1 N,
        (eFun θ ((n : ℝ) + 1 / 2) - (FFun θ ((n : ℝ) + 1) - FFun θ (n : ℝ)))) +
      (FFun θ ((N : ℝ) + 1) - FFun θ (N : ℝ)) - FFun θ 1 := by
    rw [hS]
    dsimp [FFun, eFun]
    ring
  rw [hsub]
  have hb1 : ‖∑ n ∈ Finset.Icc 1 N,
      (Complex.exp (Complex.I * (θ : ℂ) * ((harmonic n : ℝ) : ℂ)) - eFun θ ((n : ℝ) + 1 / 2))‖ ≤
      |θ| / 12 := by
    calc ‖∑ n ∈ Finset.Icc 1 N,
          (Complex.exp (Complex.I * (θ : ℂ) * ((harmonic n : ℝ) : ℂ)) - eFun θ ((n : ℝ) + 1 / 2))‖
        ≤ ∑ n ∈ Finset.Icc 1 N,
          ‖Complex.exp (Complex.I * (θ : ℂ) * ((harmonic n : ℝ) : ℂ)) - eFun θ ((n : ℝ) + 1 / 2)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, |θ| / 12 * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hhd := hDiff_bounds hn1
          have heq1 : Complex.I * (θ : ℂ) * ((harmonic n : ℝ) : ℂ) =
              Complex.I * ((θ * (harmonic n : ℝ) : ℝ) : ℂ) := by push_cast; ring
          have heq2 : eFun θ ((n : ℝ) + 1 / 2) =
              Complex.exp (Complex.I * ((θ * (Real.log ((n : ℝ) + 1 / 2) +
                Real.eulerMascheroniConstant) : ℝ) : ℂ)) := by
            dsimp [eFun]; congr 1; push_cast; ring
          rw [heq1, heq2]
          have hlip := norm_exp_I_mul_sub_le (θ * (harmonic n : ℝ))
            (θ * (Real.log ((n : ℝ) + 1 / 2) + Real.eulerMascheroniConstant))
          have hdiff : θ * (harmonic n : ℝ) -
              θ * (Real.log ((n : ℝ) + 1 / 2) + Real.eulerMascheroniConstant) =
              θ * (hDiff n - Real.eulerMascheroniConstant) := by
            dsimp [hDiff]; ring
          rw [hdiff, abs_mul, abs_of_nonneg hhd.1] at hlip
          calc ‖Complex.exp (Complex.I * ((θ * (harmonic n : ℝ) : ℝ) : ℂ)) -
                Complex.exp (Complex.I * ((θ * (Real.log ((n : ℝ) + 1 / 2) +
                  Real.eulerMascheroniConstant) : ℝ) : ℂ))‖
              ≤ |θ| * (hDiff n - Real.eulerMascheroniConstant) := hlip
            _ ≤ |θ| * (1 / (12 * (n : ℝ) * ((n : ℝ) + 1))) := by gcongr; exact hhd.2
            _ = |θ| / 12 * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
                simp only [one_div, mul_inv_rev]; ring
      _ = |θ| / 12 * ∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
          rw [Finset.mul_sum]
      _ = |θ| / 12 * (1 - 1 / ((N : ℝ) + 1)) := by rw [sum_inv_mul_succ_le]
      _ ≤ |θ| / 12 := by
          have : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
          nlinarith [abs_nonneg θ]
  have hb2 : ‖∑ n ∈ Finset.Icc 1 N,
      (eFun θ ((n : ℝ) + 1 / 2) - (FFun θ ((n : ℝ) + 1) - FFun θ (n : ℝ)))‖ ≤
      (θ ^ 2 + 1 / 2) / 6 := by
    calc ‖∑ n ∈ Finset.Icc 1 N,
          (eFun θ ((n : ℝ) + 1 / 2) - (FFun θ ((n : ℝ) + 1) - FFun θ (n : ℝ)))‖
        ≤ ∑ n ∈ Finset.Icc 1 N,
          ‖eFun θ ((n : ℝ) + 1 / 2) - (FFun θ ((n : ℝ) + 1) - FFun θ (n : ℝ))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (θ ^ 2 + 1 / 2) / 12 * (1 / (n : ℝ) ^ 2) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          rw [norm_sub_rev]
          calc ‖(FFun θ ((n : ℝ) + 1) - FFun θ (n : ℝ)) - eFun θ ((n : ℝ) + 1 / 2)‖
              ≤ (θ ^ 2 + 1 / 2) / (12 * (n : ℝ) ^ 2) := midpoint_error θ (Finset.mem_Icc.mp hn).1
            _ = (θ ^ 2 + 1 / 2) / 12 * (1 / (n : ℝ) ^ 2) := by ring
      _ = (θ ^ 2 + 1 / 2) / 12 * ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (θ ^ 2 + 1 / 2) / 12 * 2 := by
          gcongr
          have h := sum_inv_sq_le hN
          have : 0 ≤ 1 / (N : ℝ) := by positivity
          linarith
      _ = (θ ^ 2 + 1 / 2) / 6 := by ring
  have hb3 : ‖FFun θ ((N : ℝ) + 1) - FFun θ (N : ℝ)‖ ≤ 1 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hcont : ContinuousOn (eFun θ) (Set.Icc (N : ℝ) ((N : ℝ) + 1)) :=
      fun x hx => (hasDerivAt_eFun θ (lt_of_lt_of_le hNpos hx.1)).continuousAt.continuousWithinAt
    have heq : FFun θ ((N : ℝ) + 1) - FFun θ (N : ℝ) =
        ∫ x in (N : ℝ)..((N : ℝ) + 1), eFun θ x := by
      refine (integral_eq_sub_of_hasDerivAt (f := FFun θ) (f' := eFun θ) ?_ ?_).symm
      · intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact hasDerivAt_FFun θ (lt_of_lt_of_le hNpos hx.1)
      · exact hcont.intervalIntegrable_of_Icc (by linarith)
    rw [heq]
    have := norm_integral_le_of_norm_le_const (a := (N : ℝ)) (b := (N : ℝ) + 1) (C := (1 : ℝ))
      (fun x _ => (norm_eFun θ x).le)
    simpa using this
  have hb4 : ‖FFun θ 1‖ ≤ 1 := by
    dsimp [FFun]
    rw [norm_div, norm_mul, norm_eFun, mul_one, norm_one, norm_one_add_I_mul]
    rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.one_le_sqrt.mpr (by nlinarith)
  have htri1 := norm_sub_le
    ((∑ n ∈ Finset.Icc 1 N,
        (Complex.exp (Complex.I * (θ : ℂ) * ((harmonic n : ℝ) : ℂ)) - eFun θ ((n : ℝ) + 1 / 2))) +
      (∑ n ∈ Finset.Icc 1 N,
        (eFun θ ((n : ℝ) + 1 / 2) - (FFun θ ((n : ℝ) + 1) - FFun θ (n : ℝ)))) +
      (FFun θ ((N : ℝ) + 1) - FFun θ (N : ℝ))) (FFun θ 1)
  have htri2 := norm_add_le
    ((∑ n ∈ Finset.Icc 1 N,
        (Complex.exp (Complex.I * (θ : ℂ) * ((harmonic n : ℝ) : ℂ)) - eFun θ ((n : ℝ) + 1 / 2))) +
      (∑ n ∈ Finset.Icc 1 N,
        (eFun θ ((n : ℝ) + 1 / 2) - (FFun θ ((n : ℝ) + 1) - FFun θ (n : ℝ)))))
    (FFun θ ((N : ℝ) + 1) - FFun θ (N : ℝ))
  have htri3 := norm_add_le
    (∑ n ∈ Finset.Icc 1 N,
      (Complex.exp (Complex.I * (θ : ℂ) * ((harmonic n : ℝ) : ℂ)) - eFun θ ((n : ℝ) + 1 / 2)))
    (∑ n ∈ Finset.Icc 1 N,
      (eFun θ ((n : ℝ) + 1 / 2) - (FFun θ ((n : ℝ) + 1) - FFun θ (n : ℝ))))
  have habs_sq : |θ| ≤ (1 + θ ^ 2) / 2 := by nlinarith [sq_nonneg (|θ| - 1), sq_abs θ]
  nlinarith [sq_nonneg θ]

private lemma norm_main_term (θ : ℝ) (N : ℕ) :
    ‖(N : ℂ) * Complex.exp (Complex.I * (θ : ℂ) *
      ((Real.log (N : ℝ) + Real.eulerMascheroniConstant : ℝ) : ℂ)) /
      (1 + Complex.I * (θ : ℂ))‖ = (N : ℝ) / √(1 + θ ^ 2) := by
  rw [norm_div, norm_mul, Complex.norm_natCast, norm_one_add_I_mul,
    mul_assoc, ← Complex.ofReal_mul, norm_exp_I_mul_real, mul_one]

private lemma prove_main :
    (∀ z : ℂ, ‖z‖ = 1 → ∀ N : ℕ,
      OMA.S_mo_279602_c2.S (Complex.arg z) N =
        ∑ n ∈ Finset.Icc 1 N, z ^ ((harmonic n : ℝ) : ℂ)) ∧
    ∀ θ : ℝ,
      (∀ N : ℕ, 1 ≤ N →
        ‖OMA.S_mo_279602_c2.S θ N - N * Complex.exp (Complex.I * θ *
            ((Real.log N + Real.eulerMascheroniConstant : ℝ) : ℂ)) / (1 + Complex.I * θ)‖
          ≤ 3 + θ ^ 2 / 4) ∧
      (∀ N : ℕ, 1 ≤ N → ‖OMA.S_mo_279602_c2.S θ N‖ ≤ N / √(1 + θ ^ 2) + (3 + θ ^ 2 / 4)) ∧
      Filter.Tendsto (fun N : ℕ => ‖OMA.S_mo_279602_c2.S θ N‖ / N) Filter.atTop
        (nhds (1 / √(1 + θ ^ 2))) := by
  constructor
  · intro z hz N
    have hzne : z ≠ 0 := by intro h; simp [h] at hz
    have hlog : Complex.log z = Complex.I * (Complex.arg z : ℂ) := by
      apply Complex.ext
      · simp [Complex.log_re, hz]
      · simp [Complex.log_im]
    dsimp [OMA.S_mo_279602_c2.S]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Complex.cpow_def_of_ne_zero hzne, hlog]
  · intro θ
    have ha : ∀ N : ℕ, 1 ≤ N →
        ‖OMA.S_mo_279602_c2.S θ N - N * Complex.exp (Complex.I * θ *
            ((Real.log N + Real.eulerMascheroniConstant : ℝ) : ℂ)) / (1 + Complex.I * θ)‖
          ≤ 3 + θ ^ 2 / 4 := fun N hN => main_error θ hN
    refine ⟨ha, ?_, ?_⟩
    · intro N hN
      have h1 := ha N hN
      have h2 := norm_sub_norm_le (OMA.S_mo_279602_c2.S θ N)
        ((N : ℂ) * Complex.exp (Complex.I * (θ : ℂ) *
          ((Real.log (N : ℝ) + Real.eulerMascheroniConstant : ℝ) : ℂ)) /
          (1 + Complex.I * (θ : ℂ)))
      rw [norm_main_term] at h2
      linarith
    · set C : ℝ := 3 + θ ^ 2 / 4
      have hlo : Tendsto (fun N : ℕ => 1 / √(1 + θ ^ 2) - C / (N : ℝ))
          atTop (𝓝 (1 / √(1 + θ ^ 2))) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat C)
      have hhi : Tendsto (fun N : ℕ => 1 / √(1 + θ ^ 2) + C / (N : ℝ))
          atTop (𝓝 (1 / √(1 + θ ^ 2))) := by
        simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat C)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have h1 := ha N hN
        have h2 := norm_sub_norm_le
          ((N : ℂ) * Complex.exp (Complex.I * (θ : ℂ) *
            ((Real.log (N : ℝ) + Real.eulerMascheroniConstant : ℝ) : ℂ)) /
            (1 + Complex.I * (θ : ℂ)))
          (OMA.S_mo_279602_c2.S θ N)
        rw [norm_sub_rev, norm_main_term] at h2
        have h3 : (N : ℝ) / √(1 + θ ^ 2) - C ≤ ‖OMA.S_mo_279602_c2.S θ N‖ := by linarith
        have := div_le_div_of_nonneg_right h3 hNpos.le
        have heq : 1 / √(1 + θ ^ 2) - C / (N : ℝ) = ((N : ℝ) / √(1 + θ ^ 2) - C) / (N : ℝ) := by
          field_simp [hNpos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + θ ^ 2)).ne']
        rwa [heq]
      · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have h1 := ha N hN
        have h2 := norm_sub_norm_le (OMA.S_mo_279602_c2.S θ N)
          ((N : ℂ) * Complex.exp (Complex.I * (θ : ℂ) *
            ((Real.log (N : ℝ) + Real.eulerMascheroniConstant : ℝ) : ℂ)) /
            (1 + Complex.I * (θ : ℂ)))
        rw [norm_main_term] at h2
        have h3 : ‖OMA.S_mo_279602_c2.S θ N‖ ≤ (N : ℝ) / √(1 + θ ^ 2) + C := by linarith
        have := div_le_div_of_nonneg_right h3 hNpos.le
        have heq : 1 / √(1 + θ ^ 2) + C / (N : ℝ) = ((N : ℝ) / √(1 + θ ^ 2) + C) / (N : ℝ) := by
          field_simp [hNpos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + θ ^ 2)).ne']
        rwa [heq]

end OMA.P_mo_279602_c2

theorem OMA.solution :
    (∀ z : ℂ, ‖z‖ = 1 → ∀ N : ℕ,
      OMA.S_mo_279602_c2.S (Complex.arg z) N =
        ∑ n ∈ Finset.Icc 1 N, z ^ ((harmonic n : ℝ) : ℂ)) ∧
    ∀ θ : ℝ,
      (∀ N : ℕ, 1 ≤ N →
        ‖OMA.S_mo_279602_c2.S θ N - N * Complex.exp (Complex.I * θ *
            ((Real.log N + Real.eulerMascheroniConstant : ℝ) : ℂ)) / (1 + Complex.I * θ)‖
          ≤ 3 + θ ^ 2 / 4) ∧
      (∀ N : ℕ, 1 ≤ N → ‖OMA.S_mo_279602_c2.S θ N‖ ≤ N / √(1 + θ ^ 2) + (3 + θ ^ 2 / 4)) ∧
      Filter.Tendsto (fun N : ℕ => ‖OMA.S_mo_279602_c2.S θ N‖ / N) Filter.atTop
        (nhds (1 / √(1 + θ ^ 2))) :=
  OMA.P_mo_279602_c2.prove_main
