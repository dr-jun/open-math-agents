import Mathlib

namespace LipidPools
open Real

/-- Time derivative of r=q/(2Ls) in the original model. -/
noncomputable def field (K L V k s r : ℝ) :=
  (1/2+r)/(K+s) - L*V*r/(1+2*L*s*r) - 4*k*V*L^2*s*r^2*(1+r)

/-- Cleared numerator for the crossing direction, equal to 2(K+s)(1+2Ls) r'. -/
noncomputable def P (K L V k s : ℝ) :=
  (3-2*L*K*V) + (2*L*(3-V)-16*k*V*L^2*K)*s
    -16*k*V*L^2*(1+2*L*K)*s^2 - 32*k*V*L^3*s^3

theorem ratio_equation {K L V k t : ℝ} {s q : ℝ → ℝ}
    (hK : 0<K) (hL : 0<L) (hs : 0 < s t) (hq : 0 ≤ q t)
    (ds : HasDerivAt s (-(s t/(K+s t))+k*V*(q t)^2) t)
    (dq : HasDerivAt q (L*(s t/(K+s t)-V*q t/(1+q t)-2*k*V*(q t)^2)) t) :
    HasDerivAt (fun u => q u/(2*L*s u)) (field K L V k (s t) (q t/(2*L*s t))) t := by
  apply (dq.div (ds.const_mul (2*L)) (by positivity)).congr_deriv
  unfold field
  have nc : 2*L*s t ≠ 0 := by positivity
  have cancel : 2*L*s t*(q t/(2*L*s t))=q t := by field_simp
  rw [cancel]
  have dn : 1+q t ≠ 0 := by positivity
  have dk : K+s t ≠ 0 := by positivity
  field_simp [dn,dk,nc,hL.ne',hs.ne']
  ring

theorem boundary_numerator {K L V k s : ℝ} (hK : 0<K) (hL : 0<L) (hs : 0 ≤ s) :
    2*(K+s)*(1+2*L*s)*field K L V k s 1=P K L V k s := by
  unfold field P
  have a : K+s ≠ 0 := by positivity
  have b : 1+2*L*s ≠ 0 := by positivity
  simp only [mul_one,one_pow]
  field_simp [a,b]
  ring

/-- For 2LKV<3 the crossing polynomial divided by s strictly decreases with s. -/
theorem single_switch {K L V k x y : ℝ} (hK : 0<K) (hL : 0<L) (hV : 0<V)
    (hk : 0 ≤ k) (gap : 2*L*K*V < 3) (hx : 0<x) (hxy : x<y) :
    P K L V k y / y < P K L V k x / x := by
  have hy := hx.trans hxy
  apply (div_lt_div_iff₀ hy hx).2
  have factor : P K L V k x*y - P K L V k y*x =
      (y-x)*((3-2*L*K*V) +16*k*V*L^2*(1+2*L*K)*x*y +
                32*k*V*L^3*x*y*(x+y)) := by unfold P; ring
  have pos : 0 < (y-x)*((3-2*L*K*V)+16*k*V*L^2*(1+2*L*K)*x*y+
                32*k*V*L^3*x*y*(x+y)) := by
    have hg := sub_pos.mpr gap
    have hdiff := sub_pos.mpr hxy
    positivity
  linarith only [factor,pos]

/-- The limiting ratio field is uniformly positive for 0 ≤ r ≤ 1. -/
theorem terminal_margin {K L V r : ℝ} (hK : 0<K) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    min (1/(2*K)) ((3-2*L*K*V)/(2*K))  ≤  field K L V 0 0 r := by
  have h₁ := min_le_left (1/(2*K)) ((3-2*L*K*V)/(2*K))
  have h₂ := min_le_right (1/(2*K)) ((3-2*L*K*V)/(2*K))
  have comb := add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr1))
    (mul_le_mul_of_nonneg_left h₂ hr)
  have iden : (1-r)*(1/(2*K)) + r*((3-2*L*K*V)/(2*K))=field K L V 0 0 r := by
    unfold field; simp; field_simp; ring
  linarith only [comb,iden]

/-- An explicit no-crossing region, including the endpoint 2LKV=3. -/
theorem no_switch {K L V k s : ℝ} (hK : 0<K) (hL : 0<L) (hV : 0<V) (hk : 0 ≤ k)
    (hs : 0 ≤ s) (h₀ : 3 ≤ 2*L*K*V) (h₁ : 2*L*(3-V) ≤ 16*k*V*L^2*K) :
    P K L V k s  ≤  0 := by
  unfold P
  have constPart := sub_nonpos.mpr h₀
  have linearPart := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) hs
  have quad : 0  ≤  16*k*V*L^2*(1+2*L*K)*s^2 := by positivity
  have cube : 0  ≤  32*k*V*L^3*s^3 := by positivity
  linarith only [constPart,linearPart,quad,cube]

end LipidPools
