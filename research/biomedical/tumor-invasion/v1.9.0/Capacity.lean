import Ramp

namespace DenseMatrix
open Real Set

private theorem first_term {c h ε v : ℝ} (hc : 0 < c) (hh : 0 < h)
    (he : 0 < ε) (hv : 0 < v) (he1 : ε ≤ 1) (hv1 : v ≤ 1) (hc2 : h ≤ c^2) :
    h*(1-h/c^2)/2 ≤ h/(ε+v)*(1-(h/c^2)*v/(ε+v)) := by
  have hd := add_pos he hv
  have small := (div_le_one (sq_pos_of_pos hc)).2 hc2
  have frac : v/(ε+v) ≤ 1 := (div_le_one hd).2 (by linarith)
  have p : h/2 ≤ h/(ε+v) := div_le_div_of_nonneg_left hh.le hd (by linarith)
  have q := mul_le_mul_of_nonneg_left frac (div_nonneg hh.le (sq_nonneg c))
  have qq : 1-h/c^2 ≤ 1-h/c^2*v/(ε+v) := by
    rw [mul_div_assoc]; linarith
  have := mul_le_mul p qq (sub_nonneg.mpr small) (div_pos hh hd).le
  linarith only [this]

theorem capacity_front {c h ε v : ℝ} (hc : 0 < c) (hh : 0 < h)
    (he : 0 < ε) (hv : 0 < v) (he1 : ε ≤ 1) (hv1 : v ≤ 1) (hc2 : h ≤ c^2) :
    h*(1-h/c^2)/2 ≤ capacity c h ε v := by
  have lhs := first_term hc hh he hv he1 hv1 hc2
  have tail : 0 ≤ (1-v)*h^2*ε/(c^2*(ε+v)^3) :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hv1) (sq_nonneg h)) he.le) (by positivity)
  unfold capacity; linarith

theorem capacity_rear {c h ε v : ℝ} (hc : 0 < c) (hh : 0 < h)
    (he : 0 < ε) (hv : 0 < v) (he1 : ε ≤ 1/2) (hvε : v ≤ ε) (hc2 : h ≤ c^2)
    (width : 16*c^2*ε^2 ≤ h^2) : 1 ≤ capacity c h ε v := by
  have hv1 : v ≤ 1 := by linarith
  have first := first_term hc hh he hv (by linarith) hv1 hc2
  have A : 0 ≤ h*(1-h/c^2)/2 := by
    have := (div_le_one (sq_pos_of_pos hc)).2 hc2
    exact div_nonneg (mul_nonneg hh.le (by linarith)) (by norm_num)
  have cube := pow_le_pow_left₀ (add_pos he hv).le (show ε+v ≤ 2*ε by linarith) 3
  have numerator := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 1-v by linarith) (sq_nonneg h)) he.le
  have last : 1 ≤ (1-v)*h^2*ε/(c^2*(ε+v)^3) := by
    apply (one_le_div (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left cube (sq_nonneg c),
      mul_le_mul_of_nonneg_right width he.le,numerator]
  unfold capacity; linarith
end DenseMatrix
