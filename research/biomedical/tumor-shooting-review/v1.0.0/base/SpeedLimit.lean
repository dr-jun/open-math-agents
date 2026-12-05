import FastDegradation
import WaveConstruction

namespace TumourInvasion
open Filter Set Real OMA.WaveSpeedProof OMA.S_arxiv_2107_11106
open scoped Topology

/-- The exponential barrier from MattGaiser’s trialUpper also works at 2. -/
noncomputable def upperAtTwo (a : ℝ → ℝ) (ha : ∀ s, 0 < s → a s ≤ 1) : Upper 2 a := by
  let e := fun s : ℝ => Real.exp (-2*s)
  let h := fun s : ℝ => 1-e s
  have de (s : ℝ) : HasDerivAt e (-2*e s) s := by
    simpa [e,mul_comm] using ((hasDerivAt_id s).const_mul (-2:ℝ)).exp
  have dh (s : ℝ) : HasDerivAt h (2*e s) s := by simpa [h] using (de s).const_sub 1
  let F := fun s : ℝ => h s * (2*e s) - 4*h s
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
    have hj := ((dh s).mul ((de s).const_mul 2)).sub ((dh s).const_mul 4)
    refine ⟨_,hj,?_⟩
    have he : 0 < e s := Real.exp_pos _
    have he1 : e s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    unfold h
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr (ha s hs)),mul_nonneg he.le (sub_nonneg.mpr he1.le)]

theorem two_admissible {κ d : ℝ} (hk : 0 < κ) (hd : d ∈ Ico (0:ℝ) 1) :
    (2:ℝ) ∈ waveSpeeds κ d :=
  upper_to_wave (by norm_num) hk hd (upperAtTwo _ (fun t _ => (coef_range hd t).2))

private noncomputable def leftLevel (x : ℝ) := 4*x/exp x
private noncomputable def rightLevel (x : ℝ) := 1/x^3
private noncomputable def width (x : ℝ) := x-4*log x-log 4
private noncomputable def oddsError (D x : ℝ) := D*exp (-x)
private noncomputable def phaseError (x : ℝ) := (π / width x)^2
private noncomputable def squareBound (D x : ℝ) :=
  (1-rightLevel x)/((1+oddsError D x)*(1+phaseError x))

private theorem width_formula {x : ℝ} (hx : 0 < x) :
    log (rightLevel x / leftLevel x) = width x := by
  unfold rightLevel leftLevel width
  rw [log_div (by positivity) (by positivity),log_div one_ne_zero (by positivity),
    log_div (by positivity) (exp_pos _).ne', log_mul (by norm_num) hx.ne', log_exp,log_pow, log_one]
  ring

private theorem normalized_width :
    Tendsto (fun x => width x / x) atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hconst : Tendsto (fun x : ℝ => log 4 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub (hlog.const_mul 4)).sub hconst
  simp only [mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with x hx
  unfold width; field_simp

private theorem aux_limits (D : ℝ) :
    Tendsto (squareBound D) atTop (𝓝 1) ∧
    Tendsto (fun x => x^2*(1-squareBound D x)) atTop (𝓝 (π^2)) := by
  have hxinv : Tendsto (fun x:ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hr : Tendsto rightLevel atTop (𝓝 0) := by
    unfold rightLevel
    simpa [one_div] using hxinv.pow 3
  have he : Tendsto (oddsError D) atTop (𝓝 0) := by
    unfold oddsError
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul D
  have hw : Tendsto width atTop atTop := by
    apply (normalized_width.pos_mul_atTop (by norm_num : (0:ℝ)<1) tendsto_id).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with x hx
    change width x / x * x = width x; field_simp
  have hπ : Tendsto (fun x => π/width x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hw
  have hP : Tendsto phaseError atTop (𝓝 0) := by
    unfold phaseError
    simpa using hπ.pow 2
  have hden : Tendsto (fun x => (1+oddsError D x)*(1+phaseError x)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add he).mul ((tendsto_const_nhds (x := (1:ℝ))).add hP)
  have hS : Tendsto (squareBound D) atTop (𝓝 1) := by
    unfold squareBound
    simpa [Pi.div_def, Pi.sub_def] using (((tendsto_const_nhds (x := (1:ℝ))).sub hr).div hden one_ne_zero)
  refine ⟨hS,?_⟩
  have hex : Tendsto (fun x => x^2*oddsError D x) atTop (𝓝 0) := by
    simpa [oddsError,mul_left_comm,mul_comm,mul_assoc] using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul D
  have hpx : Tendsto (fun x => x^2 * phaseError x) atTop (𝓝 (π^2)) := by
    have h := ((tendsto_const_nhds (x := π)).div normalized_width one_ne_zero).pow 2
    simp only [div_one] at h
    exact h.congr (fun x => by dsimp [phaseError]; simp only [div_div_eq_mul_div]; ring)
  have hnum := ((hex.mul ((tendsto_const_nhds (x := (1:ℝ))).add hP)).add hpx).add hxinv
  have h := hnum.div hden one_ne_zero
  simp only [add_zero,zero_mul,zero_add,div_one] at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop (0:ℝ),hden.eventually_ne one_ne_zero] with x hx hn
  change (x^2*oddsError D x*(1+phaseError x) + x^2*phaseError x+x⁻¹) /
    ((1+oddsError D x)*(1+phaseError x)) = x^2*(1-squareBound D x)
  obtain ⟨hn₁,hn₂⟩ := mul_ne_zero_iff.mp hn
  unfold squareBound rightLevel; field_simp [hn₁,hn₂,hx]; ring

private theorem strip_envelope {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ∀ᶠ x in atTop, 2*sqrt (squareBound (d/(1-d)) x) ≤ minimalSpeed (exp x) d := by
  have htop := normalized_width.eventually (eventually_gt_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [htop,eventually_gt_atTop (1:ℝ)] with x hwidth hx
  have pos : 0 < x := by linarith
  have ha : 0 < leftLevel x := by unfold leftLevel; positivity
  have hb : 0 < rightLevel x := by unfold rightLevel; positivity
  have hb1 : rightLevel x < 1 := by
    unfold rightLevel
    apply (div_lt_one (by positivity)).2
    nlinarith [pow_lt_pow_left₀ hx (by norm_num : (0:ℝ) ≤ 1) (by decide : 3 ≠ 0)]
  have hw : 0 < width x := (div_pos_iff_of_pos_right pos).1 hwidth
  have hab : leftLevel x < rightLevel x :=
    (one_lt_div ha).mp ((log_pos_iff (div_nonneg hb.le ha.le)).mp ((width_formula pos).trans_gt hw))
  have two := two_admissible (exp_pos x) (show d ∈ Ico (0:ℝ) 1 from ⟨hd.le,hd1⟩)
  have H := minimal_bound (exp_pos x) hd hd1 ha hab hb1 ⟨2,two⟩
  convert H using 2
  unfold lowerSpeed
  congr 2
  rw [width_formula pos]
  have iden : exp x*leftLevel x/4 = x := by unfold leftLevel; field_simp
  dsimp [stripGrowth,squareBound,oddsError,phaseError]
  rw [iden]
  have hp : 0 < 1+d/(1-d)*exp (-x) := by
    have := div_pos hd (sub_pos.mpr hd1); positivity
  have hp' : 0 < width x^2+π^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos pi_pos)
  have hp'' : 0 < 1+(π/width x)^2 := by positivity
  field_simp [hw.ne',hp.ne',hp'.ne',hp''.ne']

private theorem score_limit (D : ℝ) :
    Tendsto (fun x => x^2*(2-2*sqrt (squareBound D x))) atTop (𝓝 (π^2)) := by
  obtain ⟨hs,he⟩ := aux_limits D
  have hroot : Tendsto (fun x => sqrt (squareBound D x)) atTop (𝓝 1) := by simpa using hs.sqrt
  have h := (he.const_mul 2).div ((tendsto_const_nhds (x := (1:ℝ))).add hroot) (by norm_num)
  convert h.congr' ?_ using 1
  · congr 1; ring
  filter_upwards [hs.eventually (eventually_gt_nhds (show (0:ℝ)<1 by norm_num))] with x hx
  have hr := sq_sqrt hx.le
  change 2*(x^2*(1-squareBound D x))/(1+sqrt (squareBound D x)) =
    x^2*(2-2*sqrt (squareBound D x))
  apply (div_eq_iff (show 1+sqrt (squareBound D x) ≠ 0 by positivity)).2
  linear_combination (2*x^2)*hr

/-- At fixed far-field matrix density, minimum admissible speed approaches two. -/
theorem speed_limit {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    Tendsto (fun κ => minimalSpeed κ d) atTop (𝓝 2) := by
  have hs := ((aux_limits (d/(1-d))).1.sqrt.const_mul 2)
  have hub (x:ℝ) := csInf_le (show BddBelow (waveSpeeds (exp x) d) from ⟨0,fun _ w => w.1.le⟩)
    (two_admissible (exp_pos x) (show d ∈ Ico (0:ℝ) 1 from ⟨hd.le,hd1⟩))
  have h : Tendsto (fun x => minimalSpeed (exp x) d) atTop (𝓝 2) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hs) tendsto_const_nhds
      (strip_envelope hd hd1) (Eventually.of_forall hub)
  apply (h.comp tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with κ hk using by simp [exp_log hk]

/-- Eventual one-sided speed deficit estimate, for every tolerance above π². -/
theorem log_squared_deficit {d C : ℝ} (hd : 0 < d) (hd1 : d < 1) (hC : π^2 < C) :
    ∀ᶠ κ : ℝ in atTop, 0 ≤ (log κ)^2*(2-minimalSpeed κ d) ∧
      (log κ)^2*(2-minimalSpeed κ d) < C := by
  have h := (score_limit (d/(1-d))).eventually (eventually_lt_nhds hC)
  have hboth := (strip_envelope hd hd1).and h
  filter_upwards [tendsto_log_atTop.eventually hboth,eventually_gt_atTop (0:ℝ)] with κ H hκ
  obtain ⟨lo,hi⟩ := H
  rw [exp_log hκ] at lo
  have up : minimalSpeed κ d ≤ 2 := csInf_le ⟨0,fun _ w => w.1.le⟩ (two_admissible hκ ⟨hd.le,hd1⟩)
  exact ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr up),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left lo 2) (sq_nonneg _)) hi⟩

end TumourInvasion
