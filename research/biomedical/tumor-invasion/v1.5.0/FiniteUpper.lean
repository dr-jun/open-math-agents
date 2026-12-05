import WaveConstruction

namespace TumourInvasion
open Real Set OMA.WaveSpeedProof OMA.S_arxiv_2107_11106

/-- The residual of H(s) = 1 - exp(-2s), divided by exp(-2s). -/
private noncomputable def exponentialUpper (c : ℝ) (a : ℝ → ℝ)
    (slack : ∀ s, 0 < s → 4-c^2 ≤
      8*(1-exp (-2*s)) + c^2*(1-a s)) : Upper c a := by
  let e := fun s : ℝ => Real.exp (-2*s)
  let h := fun s : ℝ => 1-e s
  have de (s : ℝ) : HasDerivAt e (-2*e s) s := by
    simpa [e,mul_comm] using ((hasDerivAt_id s).const_mul (-2:ℝ)).exp
  have dh (s : ℝ) : HasDerivAt h (2*e s) s := by simpa [h] using (de s).const_sub 1
  let F := fun s : ℝ => h s * (2*e s) - c^2*h s
  refine ⟨h,F,fun s hs => sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)),fun s _ => ?_,?_,?_,?_,?_,?_⟩
  · unfold h e
    linarith [Real.exp_pos (-2*s)]
  · intro x _ y _ hxy
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
  · refine ⟨2,by norm_num,fun s _ => ?_⟩
    unfold h e
    linarith [Real.add_one_le_exp (-2*s)]
  · exact (fun s _ => (dh s).continuousAt.continuousWithinAt)
  · intro s _
    convert! ((dh s).pow 2).div_const 2 using 1; simp [F]; ring
  · intro s hs
    have hj := ((dh s).mul ((de s).const_mul 2)).sub ((dh s).const_mul (c^2))
    refine ⟨_,hj,?_⟩
    have he : 0 < e s := Real.exp_pos _
    have hsl := slack s hs
    change 4-c^2 ≤ 8*(1-e s)+c^2*(1-a s) at hsl
    unfold h
    nlinarith only [mul_nonneg he.le (sub_nonneg.mpr hsl)]

/-- At positive cumulative exposure, a finite fraction of ECM remains. -/
theorem matrix_remainder {κ d s : ℝ} (hk : 0 < κ) (hd : d ∈ Ioo (0:ℝ) 1)
    (hs : 0 ≤ s) : d*exp (-κ*s) ≤ 1-coef κ d s := by
  have hp := den_pos ⟨hd.1.le,hd.2⟩ κ s
  have he := exp_le_one_iff.mpr (show -κ*s ≤ 0 by nlinarith)
  have hD : oddsDen κ d s ≤ 1 := by
    unfold oddsDen
    nlinarith [mul_nonneg hd.1.le (sub_nonneg.mpr he)]
  have h : 1-coef κ d s = d*exp (-κ*s)/oddsDen κ d s := by
    apply (eq_div_iff hp.ne').mpr
    unfold coef
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
    unfold oddsDen
    ring
  rw [h,le_div_iff₀ hp]
  exact mul_le_of_le_one_right (mul_pos hd.1 (exp_pos _)).le hD

/-- Squared-speed improvement certified by splitting at any t > 0. -/
noncomputable def gain (κ d t : ℝ) : ℝ :=
  min (d*exp (-κ*t)) (8*(1-exp (-2*t)))

theorem finite_upper {κ d t : ℝ} (hk : 0 < κ) (hd : d ∈ Ioo (0:ℝ) 1)
    (ht : 0 < t) :
    sqrt (4-gain κ d t) ∈ waveSpeeds κ d ∧
    minimalSpeed κ d ≤ sqrt (4-gain κ d t) ∧ sqrt (4-gain κ d t) < 2 := by
  let δ := gain κ d t
  have cut1 : δ ≤ d*exp (-κ*t) := min_le_left _ _
  have cut2 : δ ≤ 8*(1-exp (-2*t)) := min_le_right _ _
  have hpos : 0 < δ := lt_min (mul_pos hd.1 (exp_pos _))
    (mul_pos (by norm_num) (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))))
  have he := exp_le_one_iff.mpr (show -κ*t ≤ 0 by nlinarith)
  have hd1 : δ < 1 := lt_of_le_of_lt (cut1.trans (mul_le_of_le_one_right hd.1.le he)) hd.2
  let c := sqrt (4-δ)
  have hc : 0 < c := sqrt_pos.mpr (by linarith)
  have hc2 : c^2 = 4-δ := sq_sqrt (by linarith)
  have h3 : 1 ≤ c^2 := by linarith
  have wave : c ∈ waveSpeeds κ d := by
    apply upper_to_wave hc hk ⟨hd.1.le,hd.2⟩
    apply exponentialUpper
    intro s hs
    have r := matrix_remainder hk hd hs.le
    have r0 : 0 ≤ 1-coef κ d s := (mul_pos hd.1 (exp_pos _)).le.trans r
    have cslack : 1-coef κ d s ≤ c^2*(1-coef κ d s) :=
      le_mul_of_one_le_left r0 h3
    have hg := exp_le_one_iff.mpr (show -2*s ≤ 0 by linarith)
    rcases le_total s t with hst|hts
    · have hcmp : exp (-κ*t) ≤ exp (-κ*s) := exp_le_exp.mpr (by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hst)])
      have hcut := cut1.trans ((mul_le_mul_of_nonneg_left hcmp hd.1.le).trans r)
      linarith
    · have hcmp := exp_le_exp.mpr (show -2*s ≤ -2*t by linarith)
      linarith
  exact ⟨wave,csInf_le (show BddBelow (waveSpeeds κ d) from ⟨0,fun _ h => h.1.le⟩) wave,by change c < 2; nlinarith⟩

end TumourInvasion
