import WaveConstruction

namespace DenseMatrix
open Real Set Filter OMA.WaveSpeedProof OMA.S_arxiv_2107_11106
open scoped Topology

/-- The inverse of t ↦ (1-exp(-t)+εt)/h gives the rounded linear ramp.
The slope is h v/(ε+v) with remaining height v=exp(-t). -/
theorem ramp_chart {h ε : ℝ} (hh : 0 < h) (he : 0 < ε) :
    ∃ T : ℝ → ℝ, T 0 = 0 ∧ StrictMono T ∧
      (∀ s, 1-exp (-T s)+ε*T s=h*s) ∧
      ∀ s, HasDerivAt T (h/(ε+exp (-T s))) s := by
  let X := fun t : ℝ => (1-exp (-t)+ε*t)/h
  have der (t : ℝ) : HasDerivAt X ((ε+exp (-t))/h) t := by
    apply (((((hasDerivAt_id t).neg.exp).const_sub 1).add
      ((hasDerivAt_id t).const_mul ε)).div_const h).congr_deriv
    simp [add_comm]
  have mono := strictMono_of_hasDerivAt_pos der (fun t => div_pos (by positivity) hh)
  have onto : Function.Surjective X := by
    intro s
    let t := (|h*s|+2)/ε
    have et : ε*t=|h*s|+2 := by dsimp [t]; field_simp
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hi : s ≤ X t := by
      apply (le_div_iff₀ hh).2
      have := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
      linarith [le_abs_self (h*s),et,mul_comm s h]
    have lo : X (-t) ≤ s := by
      apply (div_le_iff₀ hh).2
      rw [mul_neg,et]; linarith [neg_abs_le (h*s),exp_pos (- -t),mul_comm s h]
    exact mem_range_of_exists_le_of_exists_ge
      (continuous_iff_continuousAt.mpr fun t => (der t).continuousAt) ⟨_,lo⟩ ⟨_,hi⟩
  let E := mono.orderIsoOfSurjective X onto
  have inv s : X (E.symm s) = s := E.apply_symm_apply s
  have zeroX : X 0=0 := by simp [X]
  refine ⟨E.symm,?_,E.symm.strictMono,?_,?_⟩
  · exact mono.injective ((inv 0).trans zeroX.symm)
  · intro s
    have hs := (div_eq_iff hh.ne').1 (inv s)
    simpa [mul_comm] using hs
  · intro s
    have near := (der (E.symm s)).of_local_left_inverse E.symm.continuous.continuousAt
      (ne_of_gt (div_pos (by positivity) hh)) (Eventually.of_forall inv)
    simpa using near

/-- Exact pointwise residual ceiling for coefficient a, in v=1-H coordinates. -/
noncomputable def capacity (c h ε v : ℝ) :=
  h/(ε+v) * (1-(h/c^2)*v/(ε+v)) + (1-v)*h^2*ε/(c^2*(ε+v)^3)

theorem ramp_wave {κ d c h ε : ℝ} (hk : 0 < κ) (hd : d ∈ Ico (0:ℝ) 1)
    (hc : 0 < c) (hh : 0 < h) (he : 0 < ε)
    (bound : ∀ t : ℝ, 0 < t →
      coef κ d ((1-exp (-t)+ε*t)/h) ≤ capacity c h ε (exp (-t))) :
    c ∈ waveSpeeds κ d := by
  obtain ⟨T,T₀,Tmono,X,dT⟩ := ramp_chart hh he
  let v := fun s : ℝ => exp (-T s)
  let H := fun s : ℝ => 1-v s
  let D := fun s : ℝ => h*v s/(ε+v s)
  let F := fun s : ℝ => H s*D s-c^2*H s
  have vp s : 0 < v s := exp_pos _
  have tp s (hs : 0 < s) : 0 < T s := T₀ ▸ Tmono hs
  have vlt s (hs : 0 < s) : v s < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (tp s hs))
  have den s : ε+v s ≠ 0 := (add_pos he (vp s)).ne'
  have dv s : HasDerivAt v (-D s) s := by
    apply ((dT s).neg.exp).congr_deriv
    dsimp [D,v]; ring
  have dH s : HasDerivAt H (D s) s := by simpa [H] using (dv s).const_sub 1
  have dD s : HasDerivAt D (-(h^2*ε*v s)/(ε+v s)^3) s := by
    apply (((dv s).const_mul h).div ((dv s).const_add ε) (den s)).congr_deriv
    dsimp [D]; field_simp [den s]; ring
  apply upper_to_wave hc hk hd
  refine ⟨H,F,(fun s hs => sub_pos.mpr (vlt s hs)),
    (fun s _ => sub_lt_self _ (vp s)),?_,⟨h,hh,?_⟩,?_,?_,?_⟩
  · exact (monotone_of_hasDerivAt_nonneg dH (fun s => div_nonneg (mul_nonneg hh.le (vp s).le)
      (add_pos he (vp s)).le)).monotoneOn _
  · intro s hs
    have := mul_nonneg he.le (tp s hs).le
    change 1-exp (-T s) ≤ h*s
    linarith [X s]
  · exact (continuous_iff_continuousAt.mpr fun s => (dH s).continuousAt).continuousOn
  · intro s _
    apply (((dH s).pow 2).div_const 2).congr_deriv
    dsimp [F]; ring
  · intro s hs
    refine ⟨_,((dH s).mul (dD s)).sub ((dH s).const_mul (c^2)),?_⟩
    have eq : (1-exp (-T s)+ε*T s)/h=s := by rw [X s]; field_simp
    have B := bound (T s) (tp s hs)
    rw [eq] at B
    change coef κ d s ≤ capacity c h ε (v s) at B
    have fact := mul_le_mul_of_nonneg_right B (mul_nonneg (sq_nonneg c) (vp s).le)
    have identity : capacity c h ε (v s)*(c^2*v s) =
        c^2*D s-D s*D s-H s*(-(h^2*ε*v s)/(ε+v s)^3) := by
      dsimp [capacity,D,H]; field_simp [hc.ne',den s]; ring
    rw [identity] at fact
    change D s*D s+H s*(-(h^2*ε*v s)/(ε+v s)^3)-c^2*D s ≤ -c^2*coef κ d s*(1-H s)
    dsimp only [H] at *
    nlinarith only [fact]
end DenseMatrix
