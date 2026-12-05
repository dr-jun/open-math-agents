import InnerModel

namespace Depletion
open Set Real

/-- An initially unit TG pool and zero DG enter the depletion scale in at
most log(κ)/rate time. Variables here are the original s and q, not X and Y. -/
theorem depletion_entry {κ K L V rate T : ℝ} (hk : 1 ≤ κ) (hK : 0 < K)
    (hL : 0 < L) (hV : 0 < V) (hr : 0 < rate)
    (hra : rate ≤ 1/(4*(K+1))) (hrb : rate ≤ V*L/(1+L))
    (hT : log κ/rate ≤ T) {s q : ℝ → ℝ} (hinit : s 0 = 1 ∧ q 0 = 0)
    (pos : ∀ t ∈ Icc 0 T, 0 ≤ s t ∧ 0 ≤ q t)
    (ds : ∀ t ∈ Icc 0 T, HasDerivAt s (-s t/(K+s t)+V*κ*(q t)^2) t)
    (dq : ∀ t ∈ Icc 0 T, HasDerivAt q
      (L*(s t/(K+s t)-V*(q t/(1+q t)+2*κ*(q t)^2))) t) :
    κ*(s T+q T/L) ≤ 4/3 := by
  have hTp := (div_nonneg (log_nonneg hk) hr.le).trans hT
  let Z := fun t => s t+q t/L
  have dz t (ht : t ∈ Icc 0 T) : HasDerivAt Z (-V*(q t/(1+q t)+κ*(q t)^2)) t := by
    apply ((ds t ht).add ((dq t ht).div_const L)).congr_deriv
    field_simp; ring
  have decZ : AntitoneOn Z (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (dz t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (dz t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hq := (pos t (interior_subset ht)).2
      have hκ : 0 ≤ κ := by linarith
      rw [(dz t (interior_subset ht)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  let W := fun t => s t+(3/4)*(q t/L)
  let E := fun t => exp (rate*t)*W t
  have derivW t (ht : t ∈ Icc 0 T) : HasDerivAt W
      (-(1/4)*(s t/(K+s t))-(3/4)*V*(q t/(1+q t))-(1/2)*V*κ*(q t)^2) t := by
    apply ((ds t ht).add (((dq t ht).div_const L).const_mul (3/4:ℝ))).congr_deriv
    field_simp; ring
  have derivE t (ht : t ∈ Icc 0 T) := ((((hasDerivAt_id' t).const_mul rate).exp).mul (derivW t ht))
  have decE : AntitoneOn E (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (derivE t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (derivE t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t hit
      have ht := interior_subset hit
      obtain ⟨hs,hq⟩ := pos t ht
      have mz := decZ (left_mem_Icc.mpr hTp) ht ht.1
      change s t+q t/L ≤ s 0+q 0/L at mz
      rw [hinit.1,hinit.2,zero_div,add_zero] at mz
      have hs1 : s t ≤ 1 := by linarith [div_nonneg hq hL.le]
      have hql : q t ≤ L := by
        have := (div_le_iff₀ hL).mp (show q t/L ≤ 1 by linarith); linarith
      have hu : rate*(s t) ≤ (1/4)*(s t/(K+s t)) := by
        have bound : rate*(K+s t) ≤ 1/4 := by
          have hh := (le_div_iff₀ (by positivity : 0 < 4*(K+1))).mp hra
          nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hs1)]
        rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < K+s t)]
        nlinarith only [mul_le_mul_of_nonneg_right bound hs]
      have hv : rate*(q t/L) ≤ V*(q t/(1+q t)) := by
        have bound : rate*(1+q t) ≤ V*L := by
          have hh := (le_div_iff₀ (by positivity : 0 < 1+L)).mp hrb
          nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hql)]
        rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hL (by positivity : 0 < 1+q t)]
        nlinarith only [mul_le_mul_of_nonneg_right bound hq]
      have damp : 0 ≤ V*κ*(q t)^2 := mul_nonneg (mul_nonneg hV.le (by linarith)) (sq_nonneg _)
      change deriv ((fun t : ℝ => exp (rate*t)) * W) t ≤ 0
      rw [(derivE t ht).deriv]
      dsimp [W]
      nlinarith only [mul_nonneg (exp_pos (rate*t)).le (sub_nonneg.mpr hu),
        mul_nonneg (exp_pos (rate*t)).le (sub_nonneg.mpr hv),
        mul_nonneg (exp_pos (rate*t)).le damp]
  have ew := decE (left_mem_Icc.mpr hTp) (right_mem_Icc.mpr hTp) hTp
  change exp (rate*T)*W T ≤ exp (rate*0)*W 0 at ew
  simp only [mul_zero,exp_zero,one_mul,W,hinit.1,hinit.2,zero_div,mul_zero,add_zero] at ew
  have he : κ ≤ exp (rate*T) := by
    rw [← exp_log (by linarith : 0 < κ)]
    apply exp_le_exp.mpr
    linarith [(div_le_iff₀ hr).mp hT]
  obtain ⟨hs,hq⟩ := pos T (right_mem_Icc.mpr hTp)
  have hn : 0 ≤ s T+(3/4)*(q T/L) := by positivity
  nlinarith only [ew,mul_nonneg (sub_nonneg.mpr he) hn,mul_nonneg (by linarith : 0 ≤ κ) hs]

end Depletion
