import DenseBounds
import Capacity

namespace DenseMatrix
open Set Filter Real OMA.WaveSpeedProof OMA.S_arxiv_2107_11106
open scoped Topology

/-- Every strictly supercritical multiplier gives an actual wave at high density. -/
theorem eventual_wave {k q : ℝ} (hk : 0 < k) (hq : 1 < q) :
    ∀ᶠ x : ℝ in atTop, q/x ∈ waveSpeeds k (density k (x^2)) := by
  let M := (1+q^2)/2
  let E := M/(4*q)
  let B := (M-1)/(2*E)
  let η := (M-1)/(2*M)
  have qpos : 0 < q := by linarith
  have q2 := sq_pos_of_pos qpos
  have M1 : 1 < M := by dsimp [M]; nlinarith [sq_nonneg (q-1)]
  have Mp : 0 < M := by linarith
  have Mq : M < q^2 := by dsimp [M]; nlinarith [sq_nonneg (q-1)]
  have Ep : 0 < E := by dsimp [E]; positivity
  have Bp : 0 < B := div_pos (sub_pos.mpr M1) (by positivity)
  have ηp : 0 < η := div_pos (sub_pos.mpr M1) (by positivity)
  have identity : 1+E*B = M*(1-η) := by
    dsimp [B,η]; field_simp; ring
  have rear : Tendsto (fun x : ℝ => x*exp (-B*x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 B Bp
  have front : Tendsto (fun x : ℝ => x^2*exp (-(k*η)*x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (k*η) (mul_pos hk ηp)
  have P : 0 < M*(1-M/q^2)/2 := by
    have := (div_lt_one q2).2 Mq
    positivity
  filter_upwards [eventually_ge_atTop (max 1 (2*E)),
    rear.eventually_lt_const Ep,front.eventually_lt_const P] with x hx small tiny
  have x1 := (le_max_left 1 (2*E)).trans hx
  have xe := (le_max_right 1 (2*E)).trans hx
  have xp : 0 < x := by linarith
  have x2 := sq_pos_of_pos xp
  let c := q/x
  let h := M/x^2
  let ε := E/x
  have cp : 0 < c := div_pos qpos xp
  have hp : 0 < h := div_pos Mp x2
  have ep : 0 < ε := div_pos Ep xp
  have ehalf : ε ≤ 1/2 := (div_le_iff₀ xp).2 (by linarith)
  have ratio : h/c^2 = M/q^2 := by dsimp [h,c]; field_simp
  have hc2 : h ≤ c^2 := by
    apply (div_le_one (sq_pos_of_pos cp)).1
    rw [ratio]; exact (div_le_one q2).2 Mq.le
  have width : 16*c^2*ε^2 ≤ h^2 := by
    apply le_of_eq
    dsimp [c,ε,h,E]; field_simp; ring
  apply ramp_wave hk ⟨(density_range _ _).1.le,(density_range _ _).2⟩ cp hp ep
  intro t ht
  let v := exp (-t)
  let s := (1-v+ε*t)/h
  have vp : 0 < v := exp_pos _
  have v1 : v ≤ 1 := exp_le_one_iff.2 (neg_nonpos.mpr ht.le)
  change coef k (density k (x^2)) s ≤ capacity c h ε v
  rw [logistic_coef]
  by_cases cut : B*x ≤ t
  · have ve : v ≤ ε := by
      apply (le_div_iff₀ xp).2
      have cmp := exp_le_exp.2 (neg_le_neg cut)
      rw [← neg_mul] at cmp
      exact (mul_le_mul_of_nonneg_right cmp xp.le).trans (by linarith only [small,mul_comm x (exp (-B*x))])
    have coef1 : 1/(1+exp (k*(x^2-s))) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [exp_pos (k*(x^2-s))])
    exact coef1.trans (capacity_rear cp hp ep vp ehalf ve hc2 width)
  · have eb : ε*(B*x)=E*B := by dsimp [ε]; field_simp
    have early : s ≤ (1-η)*x^2 := by
      apply (div_le_iff₀ hp).2
      have hs : (1-η)*x^2*h = 1+E*B := by dsimp [h]; rw [identity]; field_simp
      rw [hs]
      have := mul_le_mul_of_nonneg_left (le_of_not_ge cut) ep.le
      linarith only [this,eb,vp]
    have gap : η*x ≤ x^2-s := by
      nlinarith only [early, mul_nonneg ηp.le (mul_nonneg xp.le (sub_nonneg.mpr x1))]
    have expbound := exp_le_exp.2 (show -(k*(x^2-s)) ≤ -(k*η)*x by
      nlinarith only [mul_le_mul_of_nonneg_left gap hk.le])
    have coefb : 1/(1+exp (k*(x^2-s))) ≤ exp (-(k*η)*x) := by
      apply le_trans _ expbound
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (exp_pos _) (by linarith)
    apply coefb.trans
    apply le_trans _ (capacity_front cp hp ep vp (by linarith) v1 hc2)
    rw [ratio]
    change exp (-(k*η)*x) ≤ M/x^2*(1-M/q^2)/2
    calc
      _ ≤ (M*(1-M/q^2)/2)/x^2 := (le_div_iff₀ x2).2 (by linarith only [tiny,mul_comm (x^2) (exp (-(k*η)*x))])
      _ = _ := by ring

/-- Along d=exp(k x²)/(1+exp(k x²)), x times the minimum speed tends to one. -/
theorem sharp_dense {k : ℝ} (hk : 0 < k) :
    Tendsto (fun x : ℝ => x*minimalSpeed k (density k (x^2))) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (max 1 (2*a/(1-a)))] with x hx
    have xp := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hx)
    have bound := mul_le_mul_of_nonneg_left (minimum_lower hk xp) xp.le
    have ax := (div_lt_iff₀ (sub_pos.mpr ha)).1 ((le_max_right _ _).trans_lt hx)
    have : a < x/(x+2) := (lt_div_iff₀ (by linarith)).2 (by linarith only [ax])
    exact this.trans_le (by simpa [div_eq_mul_inv] using bound)
  · intro a ha
    let q := (1+a)/2
    have hq : 1 < q := by dsimp [q]; linarith
    filter_upwards [eventual_wave hk hq,eventually_gt_atTop (0:ℝ)] with x wave hx
    have h := csInf_le (show BddBelow (waveSpeeds k (density k (x^2))) from ⟨0,fun _ w => w.1.le⟩) wave
    have le := (le_div_iff₀ hx).1 h
    change x* sInf _ < a
    have qa : q < a := by dsimp [q]; linarith
    linarith only [le,qa,mul_comm x (sInf (waveSpeeds k (density k (x^2))))]
end DenseMatrix
