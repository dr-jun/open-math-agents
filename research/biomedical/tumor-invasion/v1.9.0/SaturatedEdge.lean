import DenseLimit
namespace DenseMatrix
open Set Filter Real OMA.S_arxiv_2107_11106
open scoped Topology

noncomputable def scale (k d : ℝ) := sqrt (log (d/(1-d))/k)

theorem scale_large {k : ℝ} (hk : 0 < k) :
    Tendsto (scale k) (𝓝[<] (1:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro b
  let t := max b 1
  have tp : 0 < t := (zero_lt_one.trans_le (le_max_right _ _))
  have hr := (density_range k (t^2)).2
  filter_upwards [(eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s:=Iio (1:ℝ))] with d hd h1
  have dd : 0 < 1-d := sub_pos.mpr h1
  have hE := exp_pos (k*t^2)
  have num := (div_lt_iff₀ (by positivity : 0 < 1+exp (k*t^2))).1 hd
  have odds : exp (k*t^2) < d/(1-d) := (lt_div_iff₀ dd).2 (by linarith only [num])
  have logb := (lt_log_iff_exp_lt (hE.trans odds)).2 odds
  have sq : t^2 ≤ log (d/(1-d))/k := (le_div_iff₀ hk).2 (by linarith only [logb,mul_comm k (t^2)])
  exact (le_max_left b 1).trans ((le_sqrt_of_sq_le sq))

theorem density_inverse {k d : ℝ} (hk : 0 < k) (hd : 1/2 < d) (h1 : d < 1) :
    density k ((scale k d)^2) = d := by
  have hd0 : 0 < d := by linarith
  have dd := sub_pos.mpr h1
  have odds : 1 < d/(1-d) := (one_lt_div dd).2 (by linarith)
  have lg := log_pos odds
  unfold scale density
  rw [sq_sqrt (div_nonneg lg.le hk.le),show k*(log (d/(1-d))/k)=log (d/(1-d)) by field_simp,
    exp_log (div_pos hd0 dd)]
  field_simp [dd.ne']; ring

/-- Sharp law for the original far-field density, from below saturation. -/
theorem sharp_density_limit {k : ℝ} (hk : 0 < k) :
    Tendsto (fun d => scale k d * minimalSpeed k d) (𝓝[<] (1:ℝ)) (𝓝 1) := by
  apply ((sharp_dense hk).comp (scale_large hk)).congr'
  filter_upwards [(eventually_gt_nhds (by norm_num : (1:ℝ)/2<1)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s:=Iio (1:ℝ))] with d hd h1
  simp only [Function.comp_apply,density_inverse hk hd h1]

theorem speed_at_saturation {k : ℝ} (hk : 0 < k) :
    Tendsto (minimalSpeed k) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have h := (sharp_density_limit hk).mul (tendsto_inv_atTop_zero.comp (scale_large hk))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [(scale_large hk).eventually_gt_atTop 0] with d hd
  change scale k d*minimalSpeed k d*(scale k d)⁻¹=_
  field_simp [hd.ne']
/-- The three interpretations of the numerical fronts in section 4.1 cannot
hold together, even if agreement with the minimum is only known near 1. -/
theorem selection_incompatibility {k : ℝ} (hk : 0 < k) {v : ℝ → ℝ}
    (agree : v =ᶠ[𝓝[<] (1:ℝ)] minimalSpeed k)
    (continuous_at_one : Tendsto v (𝓝[<] (1:ℝ)) (𝓝 (v 1))) : v 1 = 0 :=
  tendsto_nhds_unique continuous_at_one ((speed_at_saturation hk).congr' agree.symm)

end DenseMatrix
