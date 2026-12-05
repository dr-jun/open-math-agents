import SharpLaw

namespace TumourInvasion
open Real Filter Set OMA.S_arxiv_2107_11106
open scoped Topology

private theorem shrinking_window_exists {m P : ℝ} (hmP : m < P) :
    ∃ n : ℝ, 0 < n ∧ m*(1+3/n)*(1+1/n)*(1+1/n) < P := by
  have i : Tendsto (fun x : ℝ => (1:ℝ)/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have j : Tendsto (fun x : ℝ => (3:ℝ)/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h : Tendsto (fun n : ℝ => m*(1+3/n)*(1+1/n)*(1+1/n)) atTop (𝓝 m) := by
    simpa using ((((tendsto_const_nhds (x := m)).mul (j.const_add 1)).mul (i.const_add 1)).mul (i.const_add 1))
  exact ((eventually_gt_atTop (0:ℝ)).and (h.eventually (eventually_lt_nhds hmP))).exists

/-- A prescribed phase width works once the mass at the leading edge can
absorb the finite cut-off error. The strip and slope constants are explicit. -/
theorem wave_from_budget {d : ℝ → ℝ} {angle m n P : ℝ}
    (hd : ∀ᶠ x in atTop, d x ∈ Ioo (0:ℝ) 1)
    (ha : 0 < angle) (hπ : angle < π) (hm : 0 < m)
    (P0 : 0 < P) (P2 : P < 2) (hn : 0 < n)
    (hwindow : m*(1+3/n)*(1+1/n)*(1+1/n) < P)
    (hbudget : ∀ᶠ x in atTop, (m*angle)^2*(1+tan (angle/2)^2)/exp (-n) ≤ x^2*d x) :
    ∀ᶠ x : ℝ in atTop, sqrt (4-(m*(angle/x))^2) ∈ waveSpeeds (exp x) (d x) := by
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
  let N := (m*angle)^2*(1+T^2)
  have near : ∀ᶠ x : ℝ in atTop, budget x ≤ q x*d x*exp (-n) := by
    filter_upwards [hbudget,
      qq.eventually (eventually_gt_nhds (by norm_num : (1:ℝ)<4)), hd, eventually_gt_atTop (0:ℝ)]
      with x hx hq hdx hx0
    have hx' := (div_le_iff₀ (exp_pos (-n))).mp hx
    have hN : budget x * x^2 = N := by dsimp [budget,w,N]; field_simp
    have hq' := mul_le_mul_of_nonneg_right hq.le (show 0 ≤ d x*exp (-n)*x^2 by
      exact mul_nonneg (mul_nonneg hdx.1.le (exp_pos _).le) (sq_nonneg _))
    apply (le_of_mul_le_mul_right _ (sq_pos_of_pos hx0) : budget x ≤ _)
    nlinarith only [hx',hN,hq']
  have middle : Tendsto (fun x : ℝ => P*(1-exp (-x))) atTop (𝓝 P) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub tendsto_exp_neg_atTop_nhds_zero).const_mul P
  have hf : 0 < 2*(P*u/(1+3*u))*P^2 := by positivity
  have hwindow' : m*(1+3*u)*(1+u)*(1+1/n) < P := by
    simpa [u,div_eq_mul_inv] using hwindow
  filter_upwards [eventually_gt_atTop (0:ℝ),qq.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<4)),
    pl.eventually (eventually_gt_nhds P2),ph.eventually (eventually_lt_nhds (by norm_num : (2:ℝ)<3)),
    near,hd,bu.eventually (eventually_lt_nhds hf),
    middle.eventually (eventually_gt_nhds hwindow')] with x hx hq hp₁ hp₂ ha₁ hdx ha₂ ha₃
  exact tangent_wave hdx hx ha hπ hm P0 hu hn (w x) (q x) rfl rfl hq hp₁.le hp₂.le
    ha₁ ha₂.le ha₃.le

theorem varying_wave {d : ℝ → ℝ} {angle m : ℝ}
    (hd : ∀ᶠ x in atTop, d x ∈ Ioo (0:ℝ) 1)
    (hg : Tendsto (fun x => x^2*d x) atTop atTop)
    (ha : 0 < angle) (hπ : angle < π) (hm : 0 < m) (hm2 : m < 2) :
    ∀ᶠ x : ℝ in atTop, sqrt (4-(m*(angle/x))^2) ∈ waveSpeeds (exp x) (d x) := by
  let P := (m+2)/2
  obtain ⟨n,hn,hwindow⟩ := shrinking_window_exists (show m < P by dsimp [P]; linarith)
  exact wave_from_budget hd ha hπ hm (show 0 < P by dsimp [P]; positivity)
    (show P < 2 by dsimp [P]; linarith) hn hwindow (hg.eventually (eventually_ge_atTop _))

theorem score_from_wave {d : ℝ → ℝ} {angle m C : ℝ}
    (hWave : ∀ᶠ x : ℝ in atTop, sqrt (4-(m*(angle/x))^2) ∈ waveSpeeds (exp x) (d x))
    (hC : C < (m*angle)^2/4) :
    ∀ᶠ x : ℝ in atTop, C < x^2*(2-minimalSpeed (exp x) (d x)) := by
  have ww : Tendsto (fun x : ℝ => m*(angle/x)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := angle)).div_atTop tendsto_id |>.const_mul m
  have qq : Tendsto (fun x : ℝ => 4-(m*(angle/x))^2) atTop (𝓝 4) := by
    simpa using (tendsto_const_nhds (x := (4:ℝ))).sub (ww.pow 2)
  have rat : Tendsto (fun x : ℝ => (m*angle)^2/(2+sqrt (4-(m*(angle/x))^2)))
      atTop (𝓝 ((m*angle)^2/4)) := by
    convert (tendsto_const_nhds (x := (m*angle)^2)).div (qq.sqrt.const_add 2) (by positivity) using 1
    · rfl
    · norm_num
  show ∀ᶠ x : ℝ in atTop, C < x^2*(2-minimalSpeed (exp x) (d x))
  filter_upwards [hWave,rat.eventually (eventually_gt_nhds hC),
      qq.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<4)),eventually_gt_atTop (0:ℝ)] with x wave lower qpos xpos
  let c := sqrt (4-(m*(angle/x))^2)
  have cc : c^2 = 4-(m*(angle/x))^2 := sq_sqrt qpos.le
  have hratio : (m*angle)^2/(2+c) = x^2*(2-c) := by
    apply (div_eq_iff (by dsimp [c]; positivity : 2+c ≠ 0)).2
    field_simp at cc
    nlinarith only [cc]
  have up : minimalSpeed (exp x) (d x) ≤ c := csInf_le ⟨0,fun _ h => h.1.le⟩ wave
  exact (lower.trans_eq hratio).trans_le (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x))

/-- With sparse but nonzero matrix the fixed-density coefficient persists while
the product of density with squared log degradation grows without bound. -/
theorem joint_abundant {d : ℝ → ℝ} {D : ℝ} (hD : D ∈ Ioo (0:ℝ) 1)
    (hd : ∀ᶠ x in atTop, d x ∈ Ioo (0:ℝ) 1) (cap : ∀ᶠ x in atTop, d x ≤ D)
    (hg : Tendsto (fun x => x^2*d x) atTop atTop) :
    Tendsto (fun x => x^2*(2-minimalSpeed (exp x) (d x))) atTop (𝓝 (π^2)) := by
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
    exact score_from_wave (varying_wave hd hg (mul_pos pi_pos htpos) (mul_lt_of_lt_one_right pi_pos htlt)
      (mul_pos (by norm_num) htpos) (mul_lt_of_lt_one_right (by norm_num) htlt)) hscore
  · intro C hC
    have H := tendsto_exp_atTop.eventually (log_squared_deficit hD.1 hD.2 hC)
    filter_upwards [H,hd,cap] with x hx hxD hcap
    rw [log_exp] at hx
    have m := OMA.WaveSpeedProof.entire_statement.2 (exp x) (exp_pos x)
      ⟨hxD.1.le,hxD.2⟩ ⟨hD.1.le,hD.2⟩ hcap
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left m 2) (sq_nonneg x)) hx.2

/-- A nonzero critical-scale matrix density forces a positive speed deficit.
The coefficient is conservative but explicit. -/
theorem critical_positive {d : ℝ → ℝ} {B C : ℝ}
    (hd : ∀ᶠ x in atTop, d x ∈ Ioo (0:ℝ) 1)
    (hB : 0 < B) (hlow : ∀ᶠ x in atTop, B ≤ x^2*d x)
    (hC : C < (min 1 (sqrt (B*exp (-4))))^2/64) :
    ∀ᶠ x : ℝ in atTop, C < x^2*(2-minimalSpeed (exp x) (d x)) := by
  let α := min 1 (sqrt (B*exp (-4)))
  have e := exp_pos (-4)
  have ha : 0 < α := lt_min (by norm_num) (sqrt_pos.mpr (mul_pos hB e))
  have h1 : α ≤ 1 := min_le_left _ _
  have hs : α^2 ≤ B*exp (-4) := by
    have hs' := mul_self_le_mul_self ha.le (min_le_right 1 (sqrt (B*exp (-4))))
    nlinarith only [hs',sq_sqrt (mul_nonneg hB.le e.le)]
  have ht : 0 ≤ tan (α/2) := tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) (by linarith [pi_gt_three])
  have htop : tan (α/2) ≤ 1 := by
    rw [← tan_pi_div_four]
    apply strictMonoOn_tan.monotoneOn <;> first | constructor <;> linarith [pi_gt_three] | linarith [pi_gt_three]
  have ht2 : (tan (α/2))^2 ≤ 1 := by nlinarith only [mul_self_le_mul_self ht htop]
  have num : ((1/4:ℝ)*α)^2*(1+tan (α/2)^2) ≤ B*exp (-4) := by
    nlinarith only [mul_le_mul_of_nonneg_left ht2 (sq_nonneg α),hs,sq_nonneg α]
  have wave := wave_from_budget (n := 4) (P := 1) hd ha (by linarith [pi_gt_three])
    (show (0:ℝ) < 1/4 by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hlow.mono fun _ h => ((div_le_iff₀ e).2 num).trans h)
  apply score_from_wave wave
  change C < α^2/64 at hC
  linarith

end TumourInvasion
