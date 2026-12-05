import FiniteUpper

namespace TumourInvasion
open Filter Real Set OMA.S_arxiv_2107_11106
open scoped Topology

/-- Any positive coefficient below four is eventually a lower bound for
κ (2 - minimalSpeed κ d) / log κ, at fixed nonzero far-field density. -/
theorem deficit_rate {d C : ℝ} (hd : d ∈ Ioo (0:ℝ) 1)
    (hC : 0 < C) (h4 : C < 4) :
    ∀ᶠ κ : ℝ in atTop, C*log κ / κ ≤ 2-minimalSpeed κ d := by
  let θ : ℝ := (C+4)/8
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have hCθ : C < 4*θ := by dsimp [θ]; linarith
  have hfast : Tendsto (fun x : ℝ => exp ((1-θ)*x)/x) atTop atTop := by
    simpa using tendsto_exp_mul_div_rpow_atTop 1 (1-θ) (sub_pos.mpr hθ1)
  have hsmall : Tendsto (fun x : ℝ => θ*x/exp x) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      (tendsto_div_pow_mul_exp_add_atTop 1 0 1 zero_ne_one).const_mul θ
  have hratio : Tendsto (fun x : ℝ => 4*θ/(1+2*(θ*x/exp x))) atTop (𝓝 (4*θ)) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := 4*θ)).div
      ((tendsto_const_nhds (x := (1:ℝ))).add (hsmall.const_mul 2)) (by norm_num)
  suffices H : ∀ᶠ x : ℝ in atTop, C*x/exp x ≤ 2-minimalSpeed (exp x) d by
    filter_upwards [tendsto_log_atTop.eventually H,eventually_gt_atTop (0:ℝ)] with κ h hk
    simpa only [exp_log hk] using h
  filter_upwards [eventually_gt_atTop (0:ℝ),hfast.eventually_ge_atTop (4*C/d),
    (tendsto_order.mp hratio).1 C hCθ] with x hx hleft hright
  let t := θ*x/exp x
  have ht : 0 < t := div_pos (mul_pos hθ hx) (exp_pos x)
  have ht_id : exp x * t = θ*x := by dsimp [t]; field_simp
  have hleft' : 4*(C*x/exp x) ≤ d*exp (-(exp x)*t) := by
    rw [neg_mul,ht_id]
    have h := (le_div_iff₀ hx).mp hleft
    have hh : 4*C*x ≤ d*exp ((1-θ)*x) := by
      calc
        4*C*x = (4*C/d*x)*d := by field_simp [hd.1.ne']
        _ ≤ exp ((1-θ)*x)*d := mul_le_mul_of_nonneg_right h hd.1.le
        _ = _ := mul_comm _ _
    rw [show (1-θ)*x = - (θ*x)+x by ring,exp_add] at hh
    rw [mul_div_assoc',div_le_iff₀ (exp_pos x)]
    linarith
  have hright' : 4*(C*x/exp x) ≤ 8*(1-exp (-2*t)) := by
    change C < 4*θ/(1+2*t) at hright
    have h := (lt_div_iff₀ (by positivity : 0 < 1+2*t)).mp hright
    have he : exp (-2*t)*(1+2*t) ≤ 1 := by
      have hlin := Real.add_one_le_exp (2*t)
      calc
        _ ≤ exp (-2*t)*exp (2*t) := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        _ = 1 := by rw [← exp_add]; ring_nf; simp
    have hp : 4*(C*x/exp x)*(1+2*t) ≤ 16*t := by
      apply (le_of_lt ?_)
      change 4*(C*x/exp x)*(1+2*t) < 16*(θ*x/exp x)
      calc
        _ = 4*(C*(1+2*t))*(x/exp x) := by ring
        _ < 4*(4*θ)*(x/exp x) := by gcongr
        _ = _ := by ring
    apply (le_of_mul_le_mul_right (a := 1+2*t) (by nlinarith only [hp,he]) (by positivity))
  have hgain : 4*(C*x/exp x) ≤ gain (exp x) d t := le_min hleft' hright'
  obtain ⟨_,hu,_⟩ := finite_upper (exp_pos x) hd ht
  have hd1 : gain (exp x) d t ≤ 1 := by
    apply (min_le_left _ _).trans
    exact (mul_le_of_le_one_right hd.1.le (exp_le_one_iff.mpr (by nlinarith [exp_pos x]))).trans hd.2.le
  have hs := sq_sqrt (show 0 ≤ 4-gain (exp x) d t by linarith)
  nlinarith only [hs,hu,hgain,sq_nonneg (2-sqrt (4-gain (exp x) d t))]

end TumourInvasion
