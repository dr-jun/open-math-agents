import Mathlib

namespace LipolysisPhase
open Set

/-- For decreasing pool size z=R-t, a cubic relaxation dominates a quadratic
error envelope. A strict H>Q avoids any tangency qualification. -/
private theorem upper_envelope {T R H Q ε : ℝ} {e a r : ℝ → ℝ}
    (hT : T < R) (hε : 0 < ε) (hQ : 0 ≤ Q) (hH : Q < H)
    (h0 : e 0 ≤ H*ε*R^2)
    (de : ∀ t ∈ Icc 0 T, HasDerivAt e (-a t*e t+r t) t)
    (ha : ∀ t ∈ Icc 0 T, 3 ≤ a t*(R-t))
    (hr : ∀ t ∈ Icc 0 T, r t ≤ Q*ε*(R-t)) :
    ∀ t ∈ Icc 0 T, e t ≤ H*ε*(R-t)^2 := by
  intro t ht
  apply image_le_of_deriv_right_lt_deriv_boundary
    (fun x hx => (de x hx).continuousAt.continuousWithinAt)
    (fun x hx => (de x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
    (B := fun x => H*ε*(R-x)^2) (B' := fun x => -2*(H*ε)*(R-x))
    (by simpa using h0) _ _ ht
  · intro x
    convert! ((((hasDerivAt_id x).const_sub R).pow 2).const_mul (H*ε)) using 1
    simp
    ring
  · intro x hx he
    have hxl : x ∈ Icc 0 T := ⟨hx.1,hx.2.le⟩
    have z : 0 < R-x := by linarith [hx.2]
    have hpos : 0 < H := hQ.trans_lt hH
    have hrel := mul_le_mul_of_nonneg_right (ha x hxl)
      (show 0 ≤ H*ε*(R-x) by positivity)
    have hless := mul_lt_mul_of_pos_right hH (mul_pos hε z)
    rw [he]
    nlinarith only [hrel,hless,hr x hxl]

theorem absolute_envelope {T R H Q ε : ℝ} {e a r : ℝ → ℝ}
    (hT : T < R) (hε : 0 < ε) (hQ : 0 ≤ Q) (hH : Q < H)
    (h0 : |e 0| ≤ H*ε*R^2)
    (de : ∀ t ∈ Icc 0 T, HasDerivAt e (-a t*e t+r t) t)
    (ha : ∀ t ∈ Icc 0 T, 3 ≤ a t*(R-t))
    (hr : ∀ t ∈ Icc 0 T, |r t| ≤ Q*ε*(R-t)) :
    ∀ t ∈ Icc 0 T, |e t| ≤ H*ε*(R-t)^2 := by
  have hi := upper_envelope hT hε hQ hH ((le_abs_self _).trans h0) de ha
    (fun t ht => (le_abs_self _).trans (hr t ht))
  have dn t (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun x => -e x) (-a t * (-e t) + (-r t)) t := by
    convert! (de t ht).neg using 1
    ring
  have lo := upper_envelope (e := fun x => -e x) hT hε hQ hH
    ((neg_le_abs _).trans h0) dn ha (fun t ht => (neg_le_abs _).trans (hr t ht))
  intro t ht
  exact abs_le.mpr ⟨by linarith [lo t ht], hi t ht⟩

/-- A bounded discrepancy changes the physical DG and TG measurements by a
second-order amount when the pool has the same value M in both states. -/
theorem concentration_errors {δ L M y w C : ℝ}
    (hd : 0 ≤ δ) (hL : 0 < L) (h : |y-w| ≤ C*δ) :
    |δ*y-δ*w| ≤ C*δ^2 ∧
    |δ*(M-y/(2*L))-δ*(M-w/(2*L))| ≤ C*δ^2/(2*L) := by
  have H : |δ*y-δ*w| ≤ C*δ^2 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hd]
    nlinarith only [mul_le_mul_of_nonneg_left h hd]
  refine ⟨H,?_⟩
  rw [show δ*(M-y/(2*L))-δ*(M-w/(2*L)) = -(δ*y-δ*w)/(2*L) by ring,
      abs_div,abs_neg,abs_of_pos (show 0 < 2*L by positivity)]
  exact div_le_div_of_nonneg_right H (by positivity)

end LipolysisPhase
