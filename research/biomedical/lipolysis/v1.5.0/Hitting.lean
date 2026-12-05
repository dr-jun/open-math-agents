import Passage

namespace LipolysisClock
open Set Real

private theorem positive_pool {K L V κ T : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hk : 0 < κ)
    (sol : Source K L V κ T s q) :
    ∀ t ∈ Icc 0 T, 0 < pool L s q t := by
  let Y := fun t => exp (t/K)*s t
  have de t := (((hasDerivAt_id' t).div_const K).exp)
  have der t (ht : t ∈ Icc 0 T) := (de t).mul (sol.ds t ht)
  have mon : MonotoneOn Y (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (der t ht).continuousAt.continuousWithinAt)
      (fun t ht => (der t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t hit
    obtain ⟨hs,hq⟩ := sol.pos t (interior_subset hit)
    have sd : 0 < K+s t := by positivity
    have lo : s t/(K+s t) ≤ s t/K := div_le_div_of_nonneg_left hs hK (by linarith)
    have g : 0 ≤ V*κ*(q t)^2 := by positivity
    rw [(der t (interior_subset hit)).deriv]
    rw [neg_div,show exp (t/K)*(1/K)*s t = exp (t/K)*(s t/K) by ring]
    nlinarith only [mul_nonneg (exp_pos (t/K)).le (sub_nonneg.mpr lo), mul_nonneg (exp_pos (t/K)).le g]
  intro t ht
  have bd := mon ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1
  change exp (0/K)*s 0 ≤ exp (t/K)*s t at bd
  simp only [zero_div,exp_zero,one_mul,sol.start.1] at bd
  have sp := pos_of_mul_pos_right (show 0 < exp (t/K)*s t by linarith) (exp_pos _).le
  exact add_pos_of_pos_of_nonneg sp (div_nonneg (sol.pos t ht).2 (by positivity))

/-- A unique time for any given remaining fatty-acid fraction, with an explicit
bound obtained solely from the original initial data and model parameters. -/
theorem unique_passage {K L V κ a η : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hk : 0 < κ) (ha : 0 < a)
    (ha1 : a ≤ 1/(2*(K+1))) (ha2 : a ≤ L*V/(1+2*L))
    (hη : η ∈ Ioo (0:ℝ) 1) (sol : ∀ T ≥ 0, Source K L V κ T s q) :
    ∃! t : ℝ, 0 ≤ t ∧ pool L s q t = η ∧
      |t-(2*(1-η)-2*K*log η)| ≤
        (2*(1/(2*L)+V*(K+1))/(a*sqrt (K*V*κ)))*(1/sqrt η-1) := by
  let Z := pool L s q
  let v := fun t => -(s t/(K+s t)+V*(q t/(1+q t)))/2
  have z0 : Z 0 = 1 := by simp [Z,pool,(sol 0 le_rfl).start.1,(sol 0 le_rfl).start.2]
  have zp t (ht : 0 ≤ t) : 0 < Z t := positive_pool hK hL hV hk (sol t ht) t (right_mem_Icc.mpr ht)
  have dz t (ht : 0 ≤ t) : HasDerivAt Z (v t) t := pool_deriv hL (sol t ht) (right_mem_Icc.mpr ht)
  have dec t (ht : 0 ≤ t) : a*Z t ≤ -v t :=
    (clock_rates hK hL hV hk ha ha1 ha2 (sol t ht) (right_mem_Icc.mpr ht) (zp t ht)).1
  have strict : StrictAntiOn Z (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun t ht => (dz t ht).continuousAt.continuousWithinAt)
    intro t hit
    have ht : 0 ≤ t := interior_subset hit
    rw [(dz t ht).deriv]; linarith [mul_pos ha (zp t ht),dec t ht]
  let T := -log η/a
  have hT : 0 ≤ T := div_nonneg (neg_nonneg.mpr (log_nonpos hη.1.le hη.2.le)) ha.le
  let Y := fun t => exp (a*t)*Z t
  have der t (ht : t ∈ Ici (0:ℝ)) := (((hasDerivAt_id' t).const_mul a).exp).mul (dz t ht)
  have mon : AntitoneOn Y (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t ht => (der t ht).continuousAt.continuousWithinAt)
      (fun t ht => (der t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t hit
    have ht : 0 ≤ t := interior_subset hit
    rw [(der t ht).deriv]
    nlinarith only [mul_nonneg (exp_pos (a*t)).le (sub_nonneg.mpr (dec t ht))]
  have bound := mon (show (0:ℝ) ∈ Ici 0 from (le_refl (0:ℝ))) hT hT
  change exp (a*T)*Z T ≤ exp (a*0)*Z 0 at bound
  rw [show a*T = -log η by dsimp [T]; field_simp,exp_neg,exp_log hη.1,z0] at bound
  simp only [mul_zero,exp_zero,mul_one] at bound
  have endp : Z T ≤ η := by
    have h := mul_le_mul_of_nonneg_left bound hη.1.le
    simpa [← mul_assoc,hη.1.ne'] using h
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc' hT
    (fun t ht => (dz t ht.1).continuousAt.continuousWithinAt)
    (show η ∈ Icc (Z T) (Z 0) from ⟨endp,z0 ▸ hη.2.le⟩)
  have err := passage_time hK hL hV hk ha ha1 ha2 ht.1 (sol t ht.1)
    (fun y hy => zp y hy.1)
  change |t-(2*(1-Z t)-2*K*log (Z t))| ≤ _ at err
  change Z t = η at heq
  change |t-(2*(1-Z t)-2*K*log (Z t))| ≤ _*(1/sqrt (Z t)-1) at err
  rw [heq] at err
  refine ⟨t,⟨ht.1,heq,err⟩,?_⟩
  intro y hy
  exact strict.injOn hy.1 ht.1 (hy.2.1.trans heq.symm)
end LipolysisClock
