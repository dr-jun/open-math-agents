import SpeedLimit
namespace TumourInvasion
open Real Set Filter OMA.S_arxiv_2107_11106
open scoped Topology

/-- Source linear leading-edge speed bound obtained directly from finite bands. -/
theorem leading_edge_floor {κ d : ℝ} (hk : 0 < κ) (hd : d ∈ Ioo (0:ℝ) 1) :
    2*sqrt (1-d) ≤ minimalSpeed κ d := by
  apply le_csInf ⟨2,two_admissible hk ⟨hd.1.le,hd.2⟩⟩
  intro c hc
  let b := fun x : ℝ => exp (-x)
  let a := fun x : ℝ => exp (-x)*exp (-x)
  have hb : Tendsto b atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  have ha : Tendsto a atTop (𝓝 0) := by simpa [a,b] using hb.mul hb
  have he : Tendsto (fun x => exp (-(κ*a x/4))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (((ha.const_mul κ).div_const 4).neg)
  have hd0 := sub_pos.mpr hd.2
  have denom : 0 < 1 + d/(1-d) := by have := div_pos hd.1 hd0; linarith
  have hG : Tendsto (fun x => stripGrowth κ d (a x) (b x)) atTop (𝓝 (1-d)) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hb).div
      ((he.const_mul (d/(1-d))).const_add 1) (by simpa [add_comm] using denom.ne')
    convert h using 1
    · ext x; simp [stripGrowth]
    · field_simp; ring
  have hr : Tendsto (fun x : ℝ => π/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hi : Tendsto (fun x : ℝ => c^2*(1+(π/x)^2)) atTop (𝓝 (c^2)) := by
    simpa using (((hr.pow 2).const_add 1).const_mul (c^2))
  have bound : ∀ᶠ x : ℝ in atTop, 4*stripGrowth κ d (a x) (b x) ≤ c^2*(1+(π/x)^2) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have b0 : 0 < b x := exp_pos _
    have b1 : b x < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    have ab : a x < b x := by simpa [a,b] using mul_lt_mul_of_pos_left b1 b0
    have a0 : 0 < a x := mul_pos b0 b0
    have band := wave_bound hk hd.1 hd.2 a0 ab b1 hc
    have hwidth : log (b x / a x) = x := by
      dsimp [a,b]; rw [log_div (exp_pos _).ne' (mul_pos (exp_pos _) (exp_pos _)).ne',
        log_mul (exp_pos _).ne' (exp_pos _).ne',log_exp]; ring
    rw [hwidth] at band
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
    calc
      _ ≤ c^2*(x^2+π^2) := band
      _ = _ := by field_simp
  have bound' := le_of_tendsto_of_tendsto (hG.const_mul 4) hi bound
  nlinarith only [bound',sq_sqrt hd0.le,sqrt_nonneg (1-d),hc.1,sq_nonneg (c-2*sqrt (1-d))]

/-- If matrix density falls faster than inverse squared log degradation, the
normalized speed deficit vanishes. No continuity of the parameter path is needed. -/
theorem joint_sparse {d : ℝ → ℝ} (hd : ∀ᶠ x in atTop, d x ∈ Ioo (0:ℝ) 1)
    (hg : Tendsto (fun x => x^2*d x) atTop (𝓝 0)) :
    Tendsto (fun x => x^2*(2-minimalSpeed (exp x) (d x))) atTop (𝓝 0) := by
  have upper : Tendsto (fun x => 2*(x^2*d x)) atTop (𝓝 0) := by simpa using hg.const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [hd] with x hx
    have hi := csInf_le (show BddBelow (waveSpeeds (exp x) (d x)) from ⟨0,fun _ h => h.1.le⟩)
      (two_admissible (exp_pos x) ⟨hx.1.le,hx.2⟩)
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hi)
  · filter_upwards [hd] with x hx
    have floor := leading_edge_floor (exp_pos x) hx
    have hn : 0 ≤ 1-d x := (sub_pos.mpr hx.2).le
    have hsmall : 1-d x ≤ sqrt (1-d x) := by
      have sq := sq_sqrt hn
      have hi : sqrt (1-d x) ≤ 1 := sqrt_le_one.mpr (by linarith [hx.1])
      nlinarith only [sq,mul_nonneg (sqrt_nonneg (1-d x)) (sub_nonneg.mpr hi)]
    have H := mul_le_mul_of_nonneg_left (show 2-minimalSpeed (exp x) (d x) ≤ 2*d x by linarith) (sq_nonneg x)
    linarith
end TumourInvasion
