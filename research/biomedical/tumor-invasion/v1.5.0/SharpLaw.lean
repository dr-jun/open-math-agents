import Admissible
import SpeedLimit

namespace TumourInvasion
open Real Filter Set OMA.S_arxiv_2107_11106
open scoped Topology

private theorem window_exists {m P : ℝ} (hmP : m < P) :
    ∃ n : ℝ, 0 < n ∧ m*(1+3/n)*(1+1/n)*(1+1/n) < P := by
  have i : Tendsto (fun x : ℝ => (1:ℝ)/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have j : Tendsto (fun x : ℝ => (3:ℝ)/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h : Tendsto (fun n : ℝ => m*(1+3/n)*(1+1/n)*(1+1/n)) atTop (𝓝 m) := by
    simpa using ((((tendsto_const_nhds (x := m)).mul (j.const_add 1)).mul (i.const_add 1)).mul (i.const_add 1))
  exact ((eventually_gt_atTop (0:ℝ)).and (h.eventually (eventually_lt_nhds hmP))).exists

/-- The admissible speeds obtained by the phase barrier for any subcritical
phase width and any lower slope parameter below two. -/
theorem subcritical_wave {d angle m : ℝ} (hd : d ∈ Ioo (0:ℝ) 1)
    (ha : 0 < angle) (hπ : angle < π) (hm : 0 < m) (hm2 : m < 2) :
    ∀ᶠ x : ℝ in atTop, sqrt (4-(m*(angle/x))^2) ∈ waveSpeeds (exp x) d := by
  let P := (m+2)/2
  have P0 : 0 < P := by dsimp [P]; positivity
  have P2 : P < 2 := by dsimp [P]; linarith
  obtain ⟨n,hn,hwindow⟩ := window_exists (show m < P by dsimp [P]; linarith)
  let u := 1/n
  have hu : 0 < u := one_div_pos.mpr hn
  let w := fun x : ℝ => m*(angle/x)
  let q := fun x : ℝ => 4-w x^2
  let T := tan (angle/2)
  let budget := fun x : ℝ => (w x)^2*(1+T^2)
  have ww : Tendsto w atTop (𝓝 0) := by
    simpa [w] using (tendsto_const_nhds (x := angle)).div_atTop tendsto_id |>.const_mul m
  have qq : Tendsto q atTop (𝓝 4) := by
    simpa [q] using (tendsto_const_nhds (x := (4:ℝ))).sub (ww.pow 2)
  have bu : Tendsto budget atTop (𝓝 0) := by simpa [budget] using (ww.pow 2).mul_const (1+T^2)
  have pl : Tendsto (fun x => q x/2-w x*T) atTop (𝓝 2) := by
    convert (qq.div_const 2).sub (ww.mul_const T) using 1; norm_num
  have ph : Tendsto (fun x => q x/2+w x*T) atTop (𝓝 2) := by
    convert (qq.div_const 2).add (ww.mul_const T) using 1; norm_num
  have near : Tendsto (fun x => q x*d*exp (-n)-budget x) atTop (𝓝 (4*d*exp (-n))) := by
    simpa using ((qq.mul_const d).mul_const (exp (-n))).sub bu
  have middle : Tendsto (fun x : ℝ => P*(1-exp (-x))) atTop (𝓝 P) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub tendsto_exp_neg_atTop_nhds_zero).const_mul P
  have he : 0 < 4*d*exp (-n) := mul_pos (mul_pos (by norm_num) hd.1) (exp_pos _)
  have hf : 0 < 2*(P*u/(1+3*u))*P^2 := by positivity
  have hwindow' : m*(1+3*u)*(1+u)*(1+1/n) < P := by
    simpa [u,div_eq_mul_inv] using hwindow
  filter_upwards [eventually_gt_atTop (0:ℝ),qq.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<4)),
    pl.eventually (eventually_gt_nhds P2),ph.eventually (eventually_lt_nhds (by norm_num : (2:ℝ)<3)),
    near.eventually (eventually_gt_nhds he),bu.eventually (eventually_lt_nhds hf),
    middle.eventually (eventually_gt_nhds hwindow')] with x hx hq hp₁ hp₂ ha₁ ha₂ ha₃
  exact tangent_wave hd hx ha hπ hm P0 hu hn (w x) (q x) rfl rfl hq hp₁.le hp₂.le
    (sub_nonneg.mp ha₁.le) ha₂.le ha₃.le

private theorem trial_deficit {d angle m C : ℝ} (hd : d ∈ Ioo (0:ℝ) 1)
    (ha : 0 < angle) (hπ : angle < π) (hm : 0 < m) (hm2 : m < 2)
    (hC : C < (m*angle)^2/4) :
    ∀ᶠ κ : ℝ in atTop, C < (log κ)^2*(2-minimalSpeed κ d) := by
  have ww : Tendsto (fun x : ℝ => m*(angle/x)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := angle)).div_atTop tendsto_id |>.const_mul m
  have qq : Tendsto (fun x : ℝ => 4-(m*(angle/x))^2) atTop (𝓝 4) := by
    simpa using (tendsto_const_nhds (x := (4:ℝ))).sub (ww.pow 2)
  have rat : Tendsto (fun x : ℝ => (m*angle)^2/(2+sqrt (4-(m*(angle/x))^2)))
      atTop (𝓝 ((m*angle)^2/4)) := by
    convert (tendsto_const_nhds (x := (m*angle)^2)).div (qq.sqrt.const_add 2) (by positivity) using 1
    · rfl
    · norm_num
  have h : ∀ᶠ x : ℝ in atTop, C < x^2*(2-minimalSpeed (exp x) d) := by
    filter_upwards [subcritical_wave hd ha hπ hm hm2,rat.eventually (eventually_gt_nhds hC),
      qq.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<4)),eventually_gt_atTop (0:ℝ)] with x wave lower qpos xpos
    let c := sqrt (4-(m*(angle/x))^2)
    have cc : c^2 = 4-(m*(angle/x))^2 := sq_sqrt qpos.le
    have hratio : (m*angle)^2/(2+c) = x^2*(2-c) := by
      apply (div_eq_iff (by dsimp [c]; positivity : 2+c ≠ 0)).2
      field_simp at cc
      nlinarith only [cc]
    have up : minimalSpeed (exp x) d ≤ c := csInf_le ⟨0,fun _ h => h.1.le⟩ wave
    exact (lower.trans_eq hratio).trans_le (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x))
  filter_upwards [tendsto_log_atTop.eventually h,eventually_gt_atTop (0:ℝ)] with κ H hk
  simpa [exp_log hk] using H

/-- At each fixed strictly intermediate far-field ECM density, the leading
large-degradation speed deficit is π² / (log κ)². -/
theorem sharp_speed_deficit {d : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun κ : ℝ => (log κ)^2*(2-minimalSpeed κ d)) atTop (𝓝 (π^2)) := by
  apply tendsto_order.2
  constructor
  · intro C hC
    have i : Tendsto (fun x : ℝ => (1:ℝ)/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    let t := fun x : ℝ => 1-1/x
    have ht : Tendsto t atTop (𝓝 1) := by simpa [t] using (tendsto_const_nhds (x := (1:ℝ))).sub i
    have ht' : Tendsto (fun x : ℝ => ((2*t x)*(π*t x))^2/4) atTop (𝓝 (π^2)) := by
      convert (((ht.const_mul 2).mul (ht.const_mul π)).pow 2).div_const 4 using 1; congr 1; ring
    obtain ⟨x,hx,hscore⟩ := ((eventually_gt_atTop (1:ℝ)).and (ht'.eventually (eventually_gt_nhds hC))).exists
    have htpos : 0 < t x := sub_pos.mpr ((div_lt_one (by linarith)).mpr hx)
    have htlt : t x < 1 := sub_lt_self _ (one_div_pos.mpr (by linarith))
    exact trial_deficit hd (mul_pos pi_pos htpos) (mul_lt_of_lt_one_right pi_pos htlt)
      (mul_pos (by norm_num) htpos) (mul_lt_of_lt_one_right (by norm_num) htlt) hscore
  · intro C hC
    exact (log_squared_deficit hd.1 hd.2 hC).mono (fun _ h => h.2)

end TumourInvasion
