import Mathlib

open Set MeasureTheory

namespace TumourReturn

/-- Log-concavity compares the same backward displacement at two levels. -/
theorem relative_shift {W : ℝ → ℝ} (hW : ∀ s > 0, 0 < W s)
    (hlog : ConcaveOn ℝ (Ioi (0:ℝ)) (fun s => Real.log (W s)))
    {s t r : ℝ} (hst : s < t) (hr : 0 ≤ r) (hrs : r < s) :
    W (s-r) / W s ≤ W (t-r) / W t := by
  let d := t-(s-r)
  let a := (t-s)/d
  let b := r/d
  have hd : 0 < d := by dsimp [d]; linarith
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hst.le) hd.le
  have hb : 0 ≤ b := div_nonneg hr hd.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp; dsimp [d]; ring
  have hs' : s-r ∈ Ioi (0:ℝ) := sub_pos.mpr hrs
  have ht' : t ∈ Ioi (0:ℝ) := by change 0 < t; linarith
  have e₁ : a*(s-r)+b*t=s := by
    dsimp [a,b]; field_simp; dsimp [d]; ring
  have e₂ : b*(s-r)+a*t=t-r := by
    dsimp [a,b]; field_simp; dsimp [d]; ring
  have h₁ := hlog.2 hs' ht' ha hb hab
  have h₂ := hlog.2 hs' ht' hb ha (add_comm a b ▸ hab)
  simp only [smul_eq_mul, e₁, e₂] at h₁ h₂
  have hsum : Real.log (W (s-r)) + Real.log (W t) ≤
      Real.log (W (t-r)) + Real.log (W s) := by
    linear_combination (norm := (ring_nf; rfl)) h₁ + h₂ -
      (Real.log (W (s-r)) + Real.log (W t)) * hab
  have htpos := hW t ht'
  have hspos := hW s (by linarith)
  have hu := hW (s-r) hs'
  have hv := hW (t-r) (by linarith)
  apply (div_le_div_iff₀ hspos htpos).mpr
  apply (Real.log_le_log_iff (mul_pos hu htpos) (mul_pos hv hspos)).mp
  simpa [Real.log_mul hu.ne' htpos.ne', Real.log_mul hv.ne' hspos.ne'] using hsum

/-- The normalized exponential convolution appearing in the exact area formula. -/
noncomputable def kernel (W : ℝ → ℝ) (A h r : ℝ) :=
  Real.exp (r/A) * (W (h-r) / W h)

theorem normalized_convolution_strictMono {W : ℝ → ℝ} (A : ℝ) (hcont : Continuous W)
    (hzero : W 0 = 0) (hW : ∀ h > 0, 0 < W h)
    (hlog : ConcaveOn ℝ (Ioi (0:ℝ)) (fun h => Real.log (W h))) :
    StrictMonoOn (fun h => ∫ r in (0:ℝ)..h, kernel W A h r) (Ioi 0) := by
  intro s hs t ht hst
  have cont (h : ℝ) : Continuous (kernel W A h) := by
    unfold kernel
    fun_prop
  have pos {h r : ℝ} (hp : 0 < h) (hr : r < h) : 0 < kernel W A h r :=
    mul_pos (Real.exp_pos _) (div_pos (hW _ (sub_pos.mpr hr)) (hW _ hp))
  have same := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := s)
    (f := kernel W A s) (g := kernel W A t) hs.le
    ((cont s).intervalIntegrable _ _) ((cont t).intervalIntegrable _ _) (by
      intro r hr
      rcases hr.2.lt_or_eq with h | rfl
      · exact mul_le_mul_of_nonneg_left (relative_shift hW hlog hst hr.1 h) (Real.exp_pos _).le
      · simpa [kernel, hzero] using (pos ht hst).le)
  have tail : 0 < ∫ r in s..t, kernel W A t r := by
    apply intervalIntegral.integral_pos hst (cont t).continuousOn
    · intro r hr
      rcases hr.2.lt_or_eq with h | rfl
      · exact (pos ht h).le
      · simp [kernel,hzero]
    · exact ⟨s, ⟨le_rfl, hst.le⟩, pos ht hst⟩
  have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((cont t).intervalIntegrable (0:ℝ) s) ((cont t).intervalIntegrable s t)
  linarith

end TumourReturn
