import FiniteUpper

namespace TumourInvasion
open Real Set OMA.WaveSpeedProof OMA.S_arxiv_2107_11106

/-- The three spatial bands of the comparison argument, including the part of
the front where ECM is still present and the part where the slope is damped. -/
theorem band_residual {κ d q w B m P M u τ s H p z T : ℝ}
    (hk : 0 < κ) (hd : d ∈ Ioo (0:ℝ) 1) (hs : 0 < s)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hkt : κ*τ = 1)
    (hm : 0 < m) (hM : 0 < M) (hu : 0 < u) (hp0 : 0 < P) (hP : P ≤ p)
    (hB : 0 ≤ B) (hw : w = m*B) (hq : q = 4-w^2) (hq0 : 0 < q)
    (hz : z^2 ≤ T^2) (hp : p = q/2+w*z)
    (hH : P*s/(1+3*s) ≤ H)
    (hnear : w^2*(1+T^2) ≤ q*d*exp (-M))
    (hfar : w^2*(1+T^2) ≤ 2*(P*u/(1+3*u))*P^2)
    (hbulk : m*(1+3*u)*(1+u)*(1+1/M) ≤ P*(1-τ)) :
    (p-q/2)^2 + q*(1-q/4)-q*(1-coef κ d s)-2*H*p^2
      + H*(-w*B*(1+z^2)*((1-τ)/((1+s)*(s+τ)))) ≤ 0 := by
  have hH0 : 0 ≤ H := (by positivity : 0 ≤ P*s/(1+3*s)).trans hH
  have den : 0 < (1+s)*(s+τ) := by positivity
  have R := matrix_remainder hk hd hs.le
  have r0 : 0 ≤ 1-coef κ d s := (mul_pos hd.1 (exp_pos _)).le.trans R
  have w0 : 0 ≤ w := hw ▸ mul_nonneg hm.le hB
  have damp : 0 ≤ H*(w*B*(1+z^2)*((1-τ)/((1+s)*(s+τ)))) :=
    mul_nonneg hH0 (mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr ht1) den.le))
  have loss : 0 ≤ 2*H*p^2 := by positivity
  have square : (p-q/2)^2 = w^2*z^2 := by rw [hp]; ring
  have tilt : q*(1-q/4) ≤ w^2 := by rw [hq]; nlinarith [sq_nonneg (w^2)]
  rw [square]
  have budget := mul_le_mul_of_nonneg_left hz (sq_nonneg w)
  by_cases early : s ≤ M*τ
  · have unit : κ*(M*τ) = M := by rw [← mul_left_comm, hkt,mul_one]
    have hsM := (mul_le_mul_of_nonneg_left early hk.le).trans_eq unit
    have es := exp_le_exp.mpr (show -M ≤ -κ*s by linarith)
    have cmp := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left es hd.1.le).trans R) hq0.le
    linarith only [tilt,budget,hnear,cmp,damp,loss]
  by_cases late : u ≤ s
  · have mono : P*u/(1+3*u) ≤ P*s/(1+3*s) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_left late hp0.le]
    have pq : P^2 ≤ p^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hP) (show 0 ≤ p+P by linarith)]
    have far := mul_le_mul (mono.trans hH) pq (sq_nonneg P) hH0
    have mat := mul_nonneg hq0.le r0
    linarith only [tilt,budget,hfar,far,mat,damp]
  have sm : s ≤ u := (lt_of_not_ge late).le
  have eM : M*τ ≤ s := (lt_of_not_ge early).le
  have tauS : τ ≤ s / M := (le_div_iff₀ hM).2 (by linarith)
  have denom : (1+s)*(s+τ) ≤ ((1+u)*(1+1/M))*s := by
    have eq : (1+1/M)*s = s+s/M := by ring
    rw [mul_assoc,eq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hlo : P*s ≤ H*(1+3*u) :=
    ((div_le_iff₀ (by positivity)).1 hH).trans
      (mul_le_mul_of_nonneg_left (by linarith) hH0)
  have g1 := mul_le_mul_of_nonneg_right hbulk hs.le
  have g2 := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr ht1)
  have g3 := mul_le_mul_of_nonneg_left denom hm.le
  have bulk0 : m*((1+s)*(s+τ)) ≤ H*(1-τ) := by
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 1+3*u by positivity)).mp
    calc
      (1+3*u)*(m*((1+s)*(s+τ))) ≤ (1+3*u)*(m*(((1+u)*(1+1/M))*s)) :=
        mul_le_mul_of_nonneg_left g3 (by positivity)
      _ = (m*(1+3*u)*(1+u)*(1+1/M))*s := by ring
      _ ≤ _ := g1
      _ = (P*s)*(1-τ) := by ring
      _ ≤ _ := g2
      _ = _ := by ring
  have bulk : m ≤ H*((1-τ)/((1+s)*(s+τ))) := by
    rw [← mul_div_assoc,le_div_iff₀ den]; exact bulk0
  have mult := mul_le_mul_of_nonneg_left bulk (show 0 ≤ w*B*(1+z^2) by positivity)
  have identity : w*B*(1+z^2)*m = w^2*(1+z^2) := by rw [hw]; ring
  rw [identity] at mult
  have mat := mul_nonneg hq0.le r0
  linarith only [tilt,mult,mat,loss]
end TumourInvasion
