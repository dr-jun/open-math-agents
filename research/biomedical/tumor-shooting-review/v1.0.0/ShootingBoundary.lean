import ShootingOrder

namespace TumourInvasion
open Real Set OMA.WaveSpeedProof OMA.S_arxiv_2107_11106

/-- For the positive flux H*(q-H'), the coefficient-envelope slack is
present in the exact derivative. Here t=exp(b*s) and E=exp(1-t). -/
theorem barrier_flux_identity (q b t E a : ℝ) :
    q*(b*t*E) - (b*t*E)^2 - (1-E)*(b^2*t*E*(1-t)) - q*a*E =
      (q-2*b)*(b*t*E-a*E) + b^2*t*E*(t-(2*t-1)*E) + b*E*(b*t-2*a) := by ring

/-- A wave at fixed k,c transfers to any higher nonsaturated ECM density. -/
theorem higher_density_wave {k c e d : ℝ} (hk : 0 < k)
    (he : e ∈ Ico (0:ℝ) 1) (hd : d ∈ Ico (0:ℝ) 1) (hed : e ≤ d)
    (wave : c ∈ waveSpeeds k e) : c ∈ waveSpeeds k d := by
  obtain ⟨up⟩ := wave_to_upper he wave
  exact upper_to_wave wave.1 hk hd (up.lowerCoef fun s _ => coef_anti_density he hd hed k s)

/-- At a fixed sub-two speed in the stated range, this is the exact
criterion for an actual wave, including the limiting density. -/
theorem fixed_speed_density {k c d : ℝ} (hk : 0 < k) (hc : 0 < c) (hc2 : c < 2)
    (hd : d ∈ Ioo (0:ℝ) 1) (speed : 4*k ≤ (k+2)*c^2) :
    c ∈ waveSpeeds k d ↔ 1-c^2/4 ≤ d := by
  have cd : 1-c^2/4 ∈ Ioo (0:ℝ) 1 := by
    constructor
    · nlinarith only [mul_pos (sub_pos.mpr hc2) (show 0 < 2+c by linarith)]
    · nlinarith only [sq_pos_of_pos hc]
  constructor
  · intro wave
    have floor := (leading_edge_floor hk hd).trans
      (csInf_le (show BddBelow (waveSpeeds k d) from ⟨0,fun _ w => w.1.le⟩) wave)
    have sq := mul_self_le_mul_self (mul_nonneg (by norm_num) (sqrt_nonneg (1-d))) floor
    nlinarith only [sq,sq_sqrt (sub_pos.mpr hd.2).le]
  · intro h
    have bound : k ≤ 2*(1-(1-c^2/4))/(1-c^2/4) :=
      (le_div_iff₀ cd.1).mpr (by nlinarith only [speed])
    have W := (all_density_plateau cd hk bound).1
    have heq : 2*sqrt (1-(1-c^2/4)) = c := by
      rw [show 1-(1-c^2/4)=(c/2)^2 by ring, sqrt_sq (by positivity)]
      ring
    rw [heq] at W
    exact higher_density_wave hk ⟨cd.1.le,cd.2⟩ ⟨hd.1.le,hd.2⟩ h W

/-- The multiplicative remainder in the growing rear mode contains u as a factor. -/
theorem rear_factorization (c l u v m : ℝ) (hl : l*(c+l)=1) :
    (-c*v+(1-u)*u*(1-m))+(c+l)*v-l*(v+(c+l)*u) = -u*(u+m-u*m) := by
  linear_combination -u * hl

/-- Inequality for the logarithmic rear amplitude, avoiding any division
by a difference of the two positive eigenvalues. -/
theorem rear_log_bound {c l u v m : ℝ} (hc : 0 < c) (hl : 0 < l)
    (hu : 0 < u) (hv : 0 ≤ v) (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    0 ≤ u*(u+m-u*m)/(v+(c+l)*u) ∧
    u*(u+m-u*m)/(v+(c+l)*u) ≤ (u+m)/(c+l) := by
  have hp : 0 < c+l := by positivity
  have hw : 0 < v+(c+l)*u := by positivity
  constructor
  · apply div_nonneg _ hw.le
    exact mul_nonneg hu.le (by nlinarith only [mul_nonneg hu.le (sub_nonneg.mpr hm1),hm])
  · apply (div_le_div_iff₀ hw hp).mpr
    nlinarith only [mul_nonneg (add_nonneg hu.le hm) hv,
      mul_nonneg (mul_nonneg (sq_nonneg u) hm) hp.le]

/-- There is exactly one translation giving unit rear tumour amplitude. -/
theorem unique_rear_translation {A l : ℝ} (hA : 0 < A) (hl : 0 < l) :
    ∃! h : ℝ, A*exp (l*h) = 1 := by
  have unique {h : ℝ} (hyp : A*exp (l*h) = 1) : h = -log A/l := by
    have lg := congrArg log hyp
    rw [log_mul hA.ne' (exp_pos _).ne', log_exp, log_one] at lg
    apply (eq_div_iff hl.ne').mpr
    linarith only [lg, mul_comm h l]
  refine ⟨-log A/l, ?_, fun _ hh => unique hh⟩
  change A * exp (l * (-log A / l)) = 1
  rw [show l*(-log A/l) = -log A by field_simp, exp_neg, exp_log hA]
  exact mul_inv_cancel₀ hA.ne'

#print axioms fixed_speed_density
#print axioms rear_factorization
#print axioms rear_log_bound
#print axioms unique_rear_translation
#print axioms barrier_flux_identity

end TumourInvasion
