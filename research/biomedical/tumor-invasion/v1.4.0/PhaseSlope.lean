import FiniteUpper

namespace TumourInvasion
open Real Set

/-- Phase lying between -angle/2 and angle/2 over the whole half-line when x = log κ. -/
noncomputable def phase (angle x s : ℝ) :=
  (angle/x) * (log (1+s) - log (s+exp (-x))) - angle/2

theorem phase_bounds {angle x s : ℝ} (hl : 0 < angle) (hx : 0 < x) (hs : 0 ≤ s) :
    -(angle/2) ≤ phase angle x s ∧ phase angle x s ≤ angle/2 := by
  have ht : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hp : 0 < s+exp (-x) := by positivity
  have a : 0 ≤ log (1+s)-log (s+exp (-x)) := sub_nonneg.mpr (log_le_log hp (by linarith))
  have he : exp (-x)*exp x = 1 := by simp [← exp_add]
  have hx1 := (one_le_exp_iff.mpr hx.le)
  have b : 1+s ≤ (s+exp (-x))*exp x := by nlinarith [mul_le_mul_of_nonneg_left hx1 hs]
  have b' := log_le_log (by positivity : 0 < 1+s) b
  rw [log_mul hp.ne' (exp_pos _).ne',log_exp] at b'
  have eq : angle/x*x=angle := div_mul_cancel₀ _ hx.ne'
  unfold phase
  constructor
  · linarith [mul_nonneg (div_pos hl hx).le a]
  · linarith [mul_le_mul_of_nonneg_left (show log (1+s)-log (s+exp (-x)) ≤ x by linarith)
      (div_pos hl hx).le]

theorem tan_phase_bounds {angle x s : ℝ} (hl : 0 < angle) (hπ : angle < π) (hx : 0 < x) (hs : 0 ≤ s) :
    |tan (phase angle x s)| ≤ tan (angle/2) := by
  obtain ⟨lo,hi⟩ := phase_bounds hl hx hs
  have l : -(angle/2) ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have r : angle/2 ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith [pi_pos],by linarith⟩
  have mid : phase angle x s ∈ Ioo (-(π/2)) (π/2) := ⟨l.1.trans_le lo,hi.trans_lt r.2⟩
  exact abs_le.mpr ⟨by simpa only [tan_neg] using strictMonoOn_tan.monotoneOn l mid lo,
    strictMonoOn_tan.monotoneOn mid r hi⟩

theorem tan_phase_deriv {angle x s : ℝ} (hl : 0 < angle) (hπ : angle < π) (hx : 0 < x) (hs : 0 ≤ s) :
    HasDerivAt (fun t => tan (phase angle x t))
      (-(angle/x)*(1+tan (phase angle x s)^2)*((1-exp (-x))/((1+s)*(s+exp (-x))))) s := by
  obtain ⟨lo,hi⟩ := phase_bounds hl hx hs
  have mid : phase angle x s ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith,by linarith⟩
  have h1 : 0 < 1+s := by positivity
  have h2 : 0 < s+exp (-x) := by positivity
  have dp := (((((hasDerivAt_id s).const_add 1).log h1.ne').sub
    (((hasDerivAt_id s).add_const (exp (-x))).log h2.ne')).const_mul (angle/x)).sub_const (angle/2)
  have dt := (hasDerivAt_tan_of_mem_Ioo mid).comp s dp
  convert! dt using 1
  rw [show 1 / cos (phase angle x s)^2 = 1+tan (phase angle x s)^2 by
    rw [one_div, ← inv_one_add_tan_sq (cos_pos_of_mem_Ioo mid).ne',inv_inv]]
  dsimp only [id_eq]
  field_simp
  ring
end TumourInvasion
