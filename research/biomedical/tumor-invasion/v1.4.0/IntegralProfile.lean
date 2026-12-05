import FiniteUpper

namespace TumourInvasion
open Real Set MeasureTheory OMA.WaveSpeedProof OMA.S_arxiv_2107_11106

/-- Construct a wave using an integral of the front slope. The last inequality
is the flux inequality after its strictly positive exponential factor is removed. -/
theorem integral_profile_wave {κ d c P : ℝ} (hk : 0 < κ) (hd : d ∈ Ico (0:ℝ) 1)
    (hc : 0 < c) (hP : 0 < P) (p v : ℝ → ℝ)
    (hcont : ContinuousOn p (Ici 0))
    (hbound : ∀ s ≥ 0, P ≤ p s ∧ p s ≤ 3)
    (hder : ∀ s > 0, HasDerivAt p (v s) s)
    (hres : ∀ s > 0, ∀ H : ℝ, P*s/(1+3*s) ≤ H → H < 1 →
      (p s-c^2/2)^2 + c^2*(1-c^2/4) - c^2*(1-coef κ d s) -
        2*H*(p s)^2 + H*v s ≤ 0) :
    c ∈ waveSpeeds κ d := by
  let f := fun s : ℝ => p (max s 0)
  have cf : Continuous f :=
    hcont.comp_continuous (continuous_id.max continuous_const) (fun s => show (0:ℝ) ≤ max s 0 from le_max_right _ _)
  let g := fun s : ℝ => ∫ x in (0:ℝ)..s, f x
  have dg (s : ℝ) (hs : 0 ≤ s) : HasDerivAt g (p s) s := by
    simpa [g,f,max_eq_left hs] using (cf.integral_hasStrictDerivAt 0 s).hasDerivAt
  have bounds (s : ℝ) (hs : 0 ≤ s) : P*s ≤ g s ∧ g s ≤ 3*s := by
    constructor
    · have h := intervalIntegral.integral_mono_on (μ := volume) hs
        (intervalIntegrable_const (c := P)) (cf.intervalIntegrable 0 s)
        (fun x _ => (hbound (max x 0) (le_max_right _ _)).1)
      simpa [g,f, mul_comm] using h
    · have h := intervalIntegral.integral_mono_on (μ := volume) hs
        (cf.intervalIntegrable 0 s) (intervalIntegrable_const (c := (3:ℝ)))
        (fun x _ => (hbound (max x 0) (le_max_right _ _)).2)
      simpa [g,f, mul_comm] using h
  let e := fun s : ℝ => exp (-g s)
  let h := fun s : ℝ => 1-e s
  have de (s : ℝ) (hs : 0 < s) : HasDerivAt e (-p s*e s) s := by
    simpa [e,mul_comm] using ((dg s hs.le).neg.exp)
  have dh (s : ℝ) (hs : 0 < s) : HasDerivAt h (p s*e s) s := by
    simpa [h] using (de s hs).const_sub 1
  have hpos (s : ℝ) (hs : 0 < s) : 0 < h s :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ((mul_pos hP hs).trans_le (bounds s hs.le).1)))
  have hlt (s : ℝ) : h s < 1 := sub_lt_self _ (exp_pos _)
  let F := fun s : ℝ => h s*(p s*e s)-c^2*h s
  apply upper_to_wave hc hk hd
  refine ⟨h,F,hpos,fun s _ => hlt s,?_,?_,?_,?_,?_⟩
  · apply monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ))
      (fun s hs => (dh s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dh s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    have hs' : 0 < s := interior_subset hs
    rw [(dh s hs').deriv]
    exact mul_nonneg (hP.le.trans (hbound s hs'.le).1) (exp_pos _).le
  · refine ⟨3,by norm_num,fun s hs => ?_⟩
    have := add_one_le_exp (-g s)
    dsimp [h,e]; linarith [(bounds s hs.le).2]
  · exact fun s hs => (dh s hs).continuousAt.continuousWithinAt
  · intro s hs
    convert! ((dh s hs).pow 2).div_const 2 using 1; simp [F]; ring
  · intro s hs
    have derivF := ((dh s hs).mul ((hder s hs).mul (de s hs))).sub ((dh s hs).const_mul (c^2))
    refine ⟨_,derivF,?_⟩
    have he : 0 < e s := exp_pos _
    have hneg := add_one_le_exp (g s)
    have inv : e s * exp (g s) = 1 := by simp [e, ← exp_add]
    have gb := bounds s hs.le
    have first : e s*(1+g s) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hneg he.le]
    have low : P*s/(1+3*s) ≤ h s := by
      apply (div_le_iff₀ (by positivity)).2
      have ha := mul_le_mul_of_nonneg_left gb.2 (hpos s hs).le
      dsimp [h] at ha ⊢
      nlinarith
    have hr := hres s hs (h s) low (hlt s)
    have rr := mul_nonpos_of_nonneg_of_nonpos he.le hr
    dsimp [h] at rr ⊢
    nlinarith only [rr]
end TumourInvasion
