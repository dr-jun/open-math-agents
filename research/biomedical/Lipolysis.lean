import Mathlib

/-!
QSSA for intracellular lipolysis. The exact and quadratic laws are
equations (4.3) and (4.6) of arXiv:2209.06667. All variables are real.
Relative error is normalized by the positive exact concentration.
-/
namespace Lipolysis

noncomputable def exactLaw (κ q : ℝ) := 2 * κ * q^2 + q / (1+q)
def quadLaw (κ y : ℝ) := y + (2*κ-1)*y^2
noncomputable def lower (y : ℝ) := (y-y^2)/(1-y+y^2)

lemma exact_strict {κ a b : ℝ} (hk : 0 ≤ κ) (ha : 0 ≤ a) (hab : a < b) :
    exactLaw κ a < exactLaw κ b := by
  have hrat : a/(1+a) < b/(1+b) := by
    apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hsq : a^2 ≤ b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (by linarith : 0 ≤ b+a)]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hsq (by linarith)) hrat

lemma sharp_bracket {κ q y : ℝ} (hk : 0 ≤ κ) (hq : 0 ≤ q) (hy : 0 ≤ y)
    (hh : y ≤ 1/2) (eqn : exactLaw κ q = quadLaw κ y) :
    lower y ≤ q ∧ q ≤ y := by
  have den : 0 < 1-y+y^2 := by nlinarith [sq_nonneg y]
  have prod : 0 ≤ y*(1-y) := mul_nonneg hy (by linarith)
  have lo : 0 ≤ lower y := div_nonneg (by nlinarith) den.le
  have yl : lower y ≤ y := by
    unfold lower
    apply (div_le_iff₀ den).2
    nlinarith [pow_nonneg hy 3]
  have frac : lower y / (1 + lower y) = y-y^2 := by
    have h : 1 + lower y ≠ 0 := by linarith
    apply (div_eq_iff h).2
    unfold lower
    field_simp
    ring
  have hpow := pow_le_pow_left₀ lo yl 2
  have hlow : exactLaw κ (lower y) ≤ quadLaw κ y := by
    unfold exactLaw quadLaw
    rw [frac]
    nlinarith [mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ 2*κ)]
  have hhi : quadLaw κ y ≤ exactLaw κ y := by
    unfold exactLaw quadLaw
    have h : y - y^2 ≤ y/(1+y) := by
      apply (le_div_iff₀ (by linarith)).2
      nlinarith [pow_nonneg hy 3]
    linarith
  constructor
  · by_contra! bad
    linarith [exact_strict hk hq bad]
  · by_contra! bad
    linarith [exact_strict hk hy bad]

/-- Sharp relative-error envelope; multiplying out also covers zero input. -/
theorem relative_envelope {κ q y : ℝ} (hk : 0 ≤ κ) (hq : 0 ≤ q) (hy : 0 ≤ y)
    (hh : y ≤ 1/2) (eqn : exactLaw κ q = quadLaw κ y) :
    0 ≤ y-q ∧ (y-q)*(1-y) ≤ q*y^2 := by
  obtain ⟨hlo,hhi⟩ := sharp_bracket hk hq hy hh eqn
  have den : 0 < 1-y+y^2 := by nlinarith [sq_nonneg y]
  have := (div_le_iff₀ den).mp hlo
  exact ⟨sub_nonneg.mpr hhi, by linarith only [this]⟩

/-- Equality of the envelope for κ=0 at every y in the interval. -/
theorem attained_at_zero {y : ℝ} (_hy : 0 ≤ y) (hh : y ≤ 1/2) :
    exactLaw 0 (lower y) = quadLaw 0 y ∧
    (y-lower y)*(1-y) = lower y*y^2 := by
  have den : 0 < 1-y+y^2 := by nlinarith [sq_nonneg y]
  unfold exactLaw quadLaw lower
  constructor <;> field_simp <;> ring

/-- Positive parameters, V=4, s=1. The input-specific quadratic
approximation exceeds the true q by exactly one eighth of q. -/
theorem positive_parameter_witness :
    let κ : ℝ := 29/306
    let K : ℝ := 41/792
    let V : ℝ := 4
    let s : ℝ := 1
    let q : ℝ := 2/7
    let y : ℝ := 9/28
    0 < κ ∧ 0 < K ∧ 4/(1+2*κ) ≤ V ∧ 0 < s ∧ s ≤ 1 ∧
    y ≤ 1/2 ∧ exactLaw κ q = s/(K+s)/V ∧ quadLaw κ y = s/(K+s)/V ∧
    (y-q)/q = 1/8 ∧ (1:ℝ)/10 < (y-q)/q := by
  norm_num [exactLaw, quadLaw]

/-- Width certificate for two bisections. The midpoint of the remaining
quarter interval has relative error at most 1/16. -/
theorem midpoint_certificate {κ q y a b : ℝ}
    (hk : 0 ≤ κ) (hq : 0 ≤ q) (hy : 0 ≤ y) (hh : y ≤ 1/2)
    (eqn : exactLaw κ q = quadLaw κ y) (ha : a ≤ q) (hb : q ≤ b)
    (width : b-a ≤ (y-lower y)/4) : |(a+b)/2-q| ≤ q/16 := by
  obtain ⟨hlo, _⟩ := sharp_bracket hk hq hy hh eqn
  have den : 0 < 1-y+y^2 := by nlinarith [sq_nonneg y]
  have half : 2*y/3 ≤ lower y := by
    apply (le_div_iff₀ den).2
    nlinarith [mul_nonneg (mul_nonneg hy (by linarith : 0 ≤ 1-2*y))
      (by linarith : 0 ≤ 1+y)]
  rw [abs_le]
  constructor <;> linarith

/-- On the small-root branch this is precisely the input-specific square-root formula. -/
theorem quadratic_formula {κ y I : ℝ} (hk : 0 ≤ κ) (hy : 0 ≤ y)
    (hh : y ≤ 1/2) (hI : I = quadLaw κ y) :
    2*I/(Real.sqrt (1+4*(2*κ-1)*I)+1) = y := by
  have pos : 0 ≤ 1+2*(2*κ-1)*y := by nlinarith [mul_nonneg hk hy]
  have rad : 1+4*(2*κ-1)*I = (1+2*(2*κ-1)*y)^2 := by rw [hI]; unfold quadLaw; ring
  rw [rad, Real.sqrt_sq pos]
  apply (div_eq_iff (by linarith : 1+2*(2*κ-1)*y+1 ≠ 0)).2
  rw [hI]; unfold quadLaw; ring

noncomputable def bisect (κ I a b : ℝ) : ℝ × ℝ :=
  if exactLaw κ ((a+b)/2) ≤ I then ((a+b)/2,b) else (a,(a+b)/2)

lemma bisect_spec {κ q a b : ℝ} (hk : 0 ≤ κ) (ha0 : 0 ≤ a)
    (ha : a ≤ q) (hb : q ≤ b) :
    let pair := bisect κ (exactLaw κ q) a b
    0 ≤ pair.1 ∧ pair.1 ≤ q ∧ q ≤ pair.2 ∧ pair.2-pair.1 = (b-a)/2 := by
  unfold bisect
  split_ifs with h
  · have hm : (a+b)/2 ≤ q := by
      by_contra! bad
      exact (not_lt_of_ge h) (exact_strict hk (by linarith) bad)
    exact ⟨by dsimp; linarith, hm, hb, by dsimp; ring⟩
  · have hm : q ≤ (a+b)/2 := by
      by_contra! bad
      exact h (exact_strict hk (by linarith) bad).le
    exact ⟨ha0, ha, hm, by dsimp; ring⟩

theorem two_bisections {κ q y : ℝ} (hk : 0 ≤ κ) (hq : 0 ≤ q) (hy : 0 ≤ y)
    (hh : y ≤ 1/2) (eqn : exactLaw κ q = quadLaw κ y) :
    let first := bisect κ (quadLaw κ y) (lower y) y
    let second := bisect κ (quadLaw κ y) first.1 first.2
    |(second.1+second.2)/2-q| ≤ q/16 := by
  rw [← eqn]
  have lo : 0 ≤ lower y := by
    unfold lower
    exact div_nonneg (by nlinarith [mul_nonneg hy (by linarith : 0 ≤ 1-y)])
      (by nlinarith [sq_nonneg y])
  obtain ⟨hl,hu⟩ := sharp_bracket hk hq hy hh eqn
  obtain ⟨p0,pl,pu,pw⟩ := bisect_spec hk lo hl hu
  obtain ⟨_,sl,su,sw⟩ := bisect_spec hk p0 pl pu
  exact midpoint_certificate hk hq hy hh eqn sl su (by linarith only [pw,sw])

#print axioms quadratic_formula
#print axioms two_bisections
#print axioms relative_envelope
#print axioms attained_at_zero
#print axioms positive_parameter_witness
#print axioms midpoint_certificate
end Lipolysis
