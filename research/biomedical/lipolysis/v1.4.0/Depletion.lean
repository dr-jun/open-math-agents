import Mathlib

namespace Depletion
open Set Filter Real
open scoped Topology

/-- The exact scaled reaction differs from the limiting linear hydrolysis rate by this amount. -/
theorem saturation_error {δ k x : ℝ} (hk : 0 < k) (hδ : 0 ≤ δ) (hx : 0 ≤ x) :
    x/k-x/(k+δ*x) = δ*x^2/(k*(k+δ*x)) ∧
    0 ≤ x/k-x/(k+δ*x) ∧ x/k-x/(k+δ*x) ≤ δ*x^2/k^2 := by
  have hpos : 0 < k+δ*x := by positivity
  have heq : x/k-x/(k+δ*x) = δ*x^2/(k*(k+δ*x)) := by field_simp; ring
  rw [heq]
  refine ⟨rfl,by positivity,?_⟩
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith only [mul_nonneg hk.le (mul_nonneg hδ hx)])

private theorem right_abs {f : ℝ → ℝ} {t v : ℝ} (hf : HasDerivAt f v t) :
    ∃ p : ℝ, |p| ≤ 1 ∧ p*f t = |f t| ∧
      HasDerivWithinAt (fun s => |f s|) (p*v) (Ici t) t := by
  rcases lt_trichotomy (f t) 0 with hn|hz|hp
  · exact ⟨-1,by norm_num,by simp [abs_of_neg hn],
      ((hasDerivAt_abs_neg hn).comp t hf).hasDerivWithinAt⟩
  · have ha : HasDerivWithinAt (fun s => |f s|) |v| (Ici t) t := by
      apply HasDerivWithinAt.Ici_of_Ioi
      rw [hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t from lt_irrefl t)]
      apply ((hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).abs).congr'
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      simp [slope_def_field,hz,abs_div,abs_of_pos (sub_pos.mpr hs)]
    by_cases hv : 0 ≤ v
    · exact ⟨1,by norm_num,by simp [hz],by simpa [abs_of_nonneg hv] using ha⟩
    · exact ⟨-1,by norm_num,by simp [hz],by simpa [abs_of_neg (lt_of_not_ge hv)] using ha⟩
  · exact ⟨1,by norm_num,by simp [abs_of_pos hp],
      ((hasDerivAt_abs_pos hp).comp t hf).hasDerivWithinAt⟩

private theorem signed_le_abs {p x : ℝ} (hp : |p| ≤ 1) : p*x ≤ |x| :=
  (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg x) hp)

/-- Time-uniform error estimate for the two concentration differences, with
v denoting the DG difference divided by L. The transfer coupling b may vary in time. -/
theorem uniform_error {a g rate R T : ℝ} (hT : 0 ≤ T) (hl : 0 < rate)
    (ha : 4*rate ≤ a) (hg : rate ≤ g) {u v b r w : ℝ → ℝ}
    (du : ∀ t ∈ Icc 0 T, HasDerivAt u (-a*u t + b t*v t + r t) t)
    (dv : ∀ t ∈ Icc 0 T, HasDerivAt v (a*u t-(g+2*b t)*v t+w t) t)
    (hb : ∀ t ∈ Icc 0 T, 0 ≤ b t)
    (hr : ∀ t ∈ Icc 0 T, |r t|+(3/4)*|w t| ≤ R) :
    |u T|+(3/4)*|v T| ≤ max (|u 0|+(3/4)*|v 0|) (R/rate) := by
  let D := fun t : ℝ => |u t|+(3/4)*|v t|
  let B := max (D 0) (R/rate)
  have hc : ContinuousOn D (Icc 0 T) := fun t ht =>
    ((du t ht).continuousAt.abs.add (continuousAt_const.mul (dv t ht).continuousAt.abs)).continuousWithinAt
  have slopeBound t (ht : t ∈ Icc 0 T) :
      ∃ d, HasDerivWithinAt D d (Ici t) t ∧ d ≤ -rate*D t+R := by
    obtain ⟨p,hp,hpu,dp⟩ := right_abs (du t ht)
    obtain ⟨q,hq,hqv,dq⟩ := right_abs (dv t ht)
    refine ⟨_,dp.add (dq.const_mul (3/4:ℝ)),?_⟩
    have h1 := mul_le_mul_of_nonneg_left (signed_le_abs (x := u t) hq) (by linarith : 0 ≤ a)
    have h2 := mul_le_mul_of_nonneg_left (signed_le_abs (x := v t) hp) (hb t ht)
    have hu := mul_nonneg (sub_nonneg.mpr ha) (abs_nonneg (u t))
    have hv := mul_nonneg (sub_nonneg.mpr hg) (abs_nonneg (v t))
    dsimp [D]
    nlinarith only [h1,h2,hu,hv,hr t ht,signed_le_abs (x := r t) hp,
      signed_le_abs (x := w t) hq,mul_nonneg (hb t ht) (abs_nonneg (v t)),
      congrArg (fun z : ℝ => a*z) hpu,congrArg (fun z : ℝ => g*z) hqv,
      congrArg (fun z : ℝ => b t*z) hqv]
  let D' := fun t => derivWithin D (Ici t) t
  have H t (ht : t ∈ Ico 0 T) : HasDerivWithinAt D (D' t) (Ici t) t ∧
      D' t ≤ -rate*D t+R := by
    obtain ⟨d,dh,hd⟩ := slopeBound t ⟨ht.1,ht.2.le⟩
    have heq : D' t = d := dh.derivWithin (uniqueDiffWithinAt_Ici t)
    rw [heq]; exact ⟨dh,hd⟩
  change D T ≤ B
  apply le_of_forall_gt_imp_ge_of_dense
  intro M hM
  have hB : D 0 ≤ M := (le_max_left _ _).trans hM.le
  have hR : R < M*rate := (div_lt_iff₀ hl).mp (lt_of_le_of_lt (le_max_right _ _) hM)
  exact image_le_of_deriv_right_lt_deriv_boundary hc (fun t ht => (H t ht).1)
    (B := fun _ => M) hB (fun t => hasDerivAt_const t M)
    (fun t ht eq => by have hd := (H t ht).2; rw [eq] at hd; linarith)
    (right_mem_Icc.mpr hT)

end Depletion
