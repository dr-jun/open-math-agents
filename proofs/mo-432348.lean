import OMAStatements.S_mo_432348

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OMA.S_mo_432348

private def z : ℂ := -1 + Complex.I
private def F (n : ℕ) (y : ℝ) : ℂ := (y : ℂ)^n * Complex.exp (z * y)
private lemma normF (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ‖F n y‖ = y^n * Real.exp (-y) := by
  simp [F, z, Complex.norm_exp, Complex.mul_re, Real.norm_eq_abs, abs_of_nonneg hy]

private lemma intF (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
  have h : IntegrableOn (fun y : ℝ => y^n * Real.exp (-y)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_rpow (s := (n : ℝ)) (p := 1) (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by norm_num)
  refine h.mono' (by unfold F; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  exact (normF n (le_of_lt hy)).le

private lemma formula (n : ℕ) :
    (∫ y in Ioi 0, F n y) = (n.factorial : ℂ) / (-z)^(n+1) := by
  have hz : z ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num [z] at this
  induction n with
  | zero =>
    simp [F, div_eq_mul_inv, integral_exp_mul_complex_Ioi (a := z) (by norm_num [z])]
  | succ n ih =>
    have hd (x : ℝ) : HasDerivAt (F (n+1)) (((n:ℂ)+1)*F n x + z*F (n+1) x) x := by
      have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by simpa only [Complex.ofReal_one] using! (hasDerivAt_id x).ofReal_comp
      convert! (h.pow (n+1)).mul ((h.const_mul z).cexp) using 1
      simp [F, Nat.cast_add_one]
      ring
    have hlim : Tendsto (F (n+1)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+1)).congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using (normF _ hx).symm
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ)) (fun x _ => hd x)
      (((intF n).const_mul ((n:ℂ)+1)).add ((intF (n+1)).const_mul z)) hlim
    rw [integral_add ((intF n).const_mul _) ((intF _).const_mul _), integral_const_mul,
      integral_const_mul, ih] at h
    rw [show F (n+1) 0 = 0 by simp [F], sub_zero] at h
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ (-z) (n+1)]
    field_simp [hz] at h ⊢
    linear_combination h

private lemma sineMoment (k : ℕ) :
    (∫ y : ℝ in Ioi 0, y^(4*k+3) * Real.exp (-y) * Real.sin y) = 0 := by
  have hi := integral_im (intF (4*k+3))
  have hd : ∀ y : ℝ, (F (4*k+3) y).im =
      y^(4*k+3) * Real.exp (-y) * Real.sin y := by
    intro y
    unfold F
    rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_im]
    simp [z, Complex.mul_im, Complex.mul_re, mul_assoc]
  change (∫ y in Ioi 0, (F (4*k+3) y).im) = _ at hi
  simp_rw [hd] at hi
  rw [hi, formula]
  have hz4 : (-z)^4 = ((-4 : ℝ) : ℂ) := by apply Complex.ext <;> norm_num [z, Complex.mul_re, Complex.mul_im, pow_succ]
  rw [show 4*k+3+1 = 4*(k+1) by omega, pow_mul, hz4]
  norm_cast


private def root (t : ℝ) := t ^ (1/4 : ℝ)
private def base (t : ℝ) := Real.exp (-root t) / 24
private def bump (t : ℝ) := base t * Real.sin (root t)
private def alt (t : ℝ) := base t + bump t

private lemma baseInt (k : ℕ) : IntegrableOn (fun t : ℝ => t^k * base t) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_rpow (s := (k:ℝ)) (p := (1/4:ℝ))
    (by have := Nat.cast_nonneg (α := ℝ) k; linarith) (by norm_num)
  simpa [base, root, div_eq_mul_inv, mul_assoc] using! h.mul_const (24:ℝ)⁻¹

private lemma bumpInt (k : ℕ) : IntegrableOn (fun t : ℝ => t^k * bump t) (Ioi 0) := by
  refine (baseInt k).mono' (by unfold bump base root; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hb : 0 ≤ t^k * base t := by unfold base; positivity
  rw [show t^k*bump t = (t^k*base t)*Real.sin (root t) by unfold bump; ring,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hb]
  exact mul_le_of_le_one_right hb (Real.abs_sin_le_one _)

private lemma cancel (k : ℕ) : mom bump k = 0 := by
  unfold mom
  rw [← integral_comp_rpow_Ioi_of_pos (p := (4:ℝ)) (by norm_num)]
  calc
    _ = ∫ y : ℝ in Ioi 0, (1/6 : ℝ) * (y^(4*k+3) * Real.exp (-y) * Real.sin y) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      unfold bump base root
      dsimp only
      rw [← Real.rpow_mul (le_of_lt hy)]
      norm_num [Real.rpow_natCast, smul_eq_mul, pow_add, pow_mul]
      ring
    _ = 0 := by rw [integral_const_mul, sineMoment, mul_zero]

private lemma momentEq (k : ℕ) : mom base k = mom alt k := by
  unfold mom alt
  simp_rw [mul_add]
  rw [integral_add (baseInt k) (bumpInt k), show (∫ t in Ioi 0, t^k*bump t) = 0 from cancel k, add_zero]

private lemma baseMass : (∫ t in Ioi 0, base t) = 1 := by
  unfold base root
  rw [integral_div, integral_exp_neg_rpow (by norm_num : (0:ℝ)<1/4)]
  norm_num [show Real.Gamma 5 = 24 by
    have h := Real.Gamma_nat_eq_factorial 4
    norm_num [Nat.factorial] at h ⊢]

private lemma basePos (t : ℝ) : 0 < base t := by unfold base; positivity

private lemma separated (k : ℕ) : event base k < event alt k := by
  have rootCont : Continuous root := by unfold root; fun_prop (disch := norm_num)
  have hc : Continuous base := by unfold base; fun_prop
  have ha : Continuous alt := by unfold alt bump; fun_prop
  have hsin (t : ℝ) (ht : 0 < t) (hle : t ≤ 1) : 0 < Real.sin (root t) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact Real.rpow_pos_of_pos ht _
    · have h1 : root t ≤ 1 := Real.rpow_le_one ht.le hle (by norm_num)
      linarith [Real.pi_gt_three]
  have hlt (t : ℝ) (hpos : 0 < t) (hle : t ≤ 1) : base t < alt t := by
    unfold alt bump
    linarith [mul_pos (basePos t) (hsin t hpos hle)]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) (by fun_prop) (by fun_prop)
  · intro t ht
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlt t ht.1 ht.2).le (pow_nonneg ht.1.le _))
      (sub_nonneg.mpr ht.2)
  · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (hlt _ (by norm_num) (by norm_num)) (by positivity)) (by norm_num)

private theorem witness : ∃ f g : ℝ → ℝ, density f ∧ density g ∧
    (∀ k, mom f k = mom g k) ∧ (∀ k, event f k < event g k) := by
  refine ⟨base, alt, ⟨fun t _ => (basePos t).le, baseMass, baseInt⟩, ⟨?_, ?_, ?_⟩, momentEq, separated⟩
  · intro t _
    have : alt t = base t * (1 + Real.sin (root t)) := by unfold alt bump; ring
    rw [this]
    exact mul_nonneg (basePos t).le (by linarith [Real.neg_one_le_sin (root t)])
  · simpa [mom, baseMass] using (momentEq 0).symm
  · intro k
    simpa [alt, mul_add] using! (baseInt k).add (bumpInt k)

end OMA.S_mo_432348

theorem OMA.solution : type_of% @OMA.S_mo_432348.main := OMA.S_mo_432348.witness
