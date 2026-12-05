import Mathlib

namespace LipidBessel
open Real

/-- The physical share of the remaining pool in TG, in the Bessel parameter. -/
noncomputable def share (t A B : ℝ) := t*A / (t*A+2*B)

/-- The scaled DG concentration in the same parameter. -/
noncomputable def dg (t A B : ℝ) := t^2*B/(4*(t*A+2*B))

theorem pool_shares {t A B L : ℝ} (ht : 0 < t) (hA : 0 < A) (hB : 0 < B) (hL : 0 < L) :
    t^2/(16*L) - dg t A B/(2*L) = t^2/(16*L)*share t A B := by
  unfold dg share
  have hp : 0 < t*A+2*B := by positivity
  field_simp [hp.ne',hL.ne']
  ring

/-- Verification of the nonlinear kinetic equation from the two Bessel derivatives.
The coordinate z=t²/(16L) has derivative t/(8L). -/
theorem profile_derivative {A B : ℝ → ℝ} {t L : ℝ} (ht : 0 < t) (hL : 0 < L)
    (hA : 0 < A t) (hB : 0 < B t)
    (da : HasDerivAt A (-(B t)) t)
    (db : HasDerivAt B (-A t - B t/t) t) :
    HasDerivAt (fun s => dg s (A s) (B s))
      ((-2*L + 2*(dg t (A t) (B t) + (dg t (A t) (B t))^2)/(t^2/(16*L)))*(t/(8*L))) t := by
  have den : 0 < t*A t+2*B t := by positivity
  have num_der := ((hasDerivAt_id t).pow 2).mul db
  have den_der := (((hasDerivAt_id t).mul da).add (db.const_mul 2)).const_mul 4
  have ne : 4*(t*A t+2*B t) ≠ 0 := by positivity
  have hh := num_der.div den_der ne
  apply hh.congr_deriv
  unfold dg
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, id_eq, Nat.reduceSub, pow_one, mul_one, one_mul, Nat.cast_ofNat]
  field_simp [ht.ne',hL.ne',den.ne']
  ring

/-- If B/A decreases while t increases then the TG fraction increases strictly. -/
theorem share_increases {s t a b p q : ℝ} (hs : 0 < s) (hst : s < t)
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (ratio : q/p ≤ b/a) : share s a b < share t p q := by
  have ht := hs.trans hst
  unfold share
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have cross := (div_le_div_iff₀ hp ha).mp ratio
  have cut := mul_lt_mul_of_pos_right hst (mul_pos hb hp)
  nlinarith only [mul_le_mul_of_nonneg_left cross hs.le,cut]

/-- Equal normalized pools occur exactly at t*K0(t)=2*K1(t). -/
theorem equal_pools {t A B : ℝ} (ht : 0 < t) (hA : 0 < A) (hB : 0 < B) :
    share t A B = 1/2 ↔ t*A = 2*B := by
  unfold share
  rw [div_eq_iff (show t*A+2*B ≠ 0 by positivity)]
  constructor <;> intro h <;> linarith

end LipidBessel
