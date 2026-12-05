import IntegralProfile
import PhaseSlope
import Matching

namespace TumourInvasion
open Real Set OMA.WaveSpeedProof OMA.S_arxiv_2107_11106

/-- A finite-parameter certificate for an actual travelling wave below speed two. -/
theorem tangent_wave {d x angle m P u M : ℝ} (hd : d ∈ Ioo (0:ℝ) 1)
    (hx : 0 < x) (ha : 0 < angle) (hπ : angle < π)
    (hm : 0 < m) (hp0 : 0 < P) (hu : 0 < u) (hM : 0 < M)
    (w q : ℝ) (hw : w = m*(angle/x)) (hq : q = 4-w^2) (hq0 : 0 < q)
    (hlo : P ≤ q/2 - w*tan (angle/2)) (hhi : q/2 + w*tan (angle/2) ≤ 3)
    (hn : w^2*(1+tan (angle/2)^2) ≤ q*d*exp (-M))
    (hf : w^2*(1+tan (angle/2)^2) ≤ 2*(P*u/(1+3*u))*P^2)
    (hb : m*(1+3*u)*(1+u)*(1+1/M) ≤ P*(1-exp (-x))) :
    sqrt q ∈ waveSpeeds (exp x) d := by
  let z := fun s => tan (phase angle x s)
  let p := fun s => q/2+w*z s
  let v := fun s => -w*(angle/x)*(1+(z s)^2)*((1-exp (-x))/((1+s)*(s+exp (-x))))
  have hw0 : 0 ≤ w := hw ▸ (mul_pos hm (div_pos ha hx)).le
  have dz (s : ℝ) (hs : 0 ≤ s) := tan_phase_deriv ha hπ hx hs
  have dp (s : ℝ) (hs : 0 ≤ s) : HasDerivAt p (v s) s := by
    convert! ((dz s hs).const_mul w).const_add (q/2) using 1; dsimp [v,z]; ring
  have bounds (s : ℝ) (hs : 0 ≤ s) : P ≤ p s ∧ p s ≤ 3 := by
    obtain ⟨lo,hi⟩ := abs_le.mp (tan_phase_bounds ha hπ hx hs)
    dsimp [p,z]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left lo hw0,mul_le_mul_of_nonneg_left hi hw0]
  apply integral_profile_wave (exp_pos x) ⟨hd.1.le,hd.2⟩ (sqrt_pos.mpr hq0) hp0 p v
    (fun s hs => (dp s hs).continuousAt.continuousWithinAt) bounds (fun s hs => dp s hs.le)
  intro s hs H hH _
  have kt : exp x*exp (-x) = 1 := by simp [← exp_add]
  have zz : (z s)^2 ≤ tan (angle/2)^2 := by
    have bound := tan_phase_bounds ha hπ hx hs.le
    have zabs := abs_nonneg (z s)
    change |z s| ≤ _ at bound
    nlinarith [mul_self_le_mul_self zabs bound,sq_abs (z s)]
  rw [sq_sqrt hq0.le]
  exact band_residual (exp_pos x) hd hs (exp_pos _) (exp_le_one_iff.mpr (by linarith))
    kt hm hM hu hp0 (bounds s hs.le).1 (div_pos ha hx).le hw hq hq0 zz rfl hH hn hf hb
end TumourInvasion
