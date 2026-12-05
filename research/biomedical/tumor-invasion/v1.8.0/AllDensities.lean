import RateScaling

namespace TumourInvasion
open Real Set OMA.WaveSpeedProof OMA.S_arxiv_2107_11106

/-- Weighted tangent-line inequality for the logistic ECM coefficient. -/
theorem exponential_envelope {d k s : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) :
    coef k d s ≤ (1-d)*exp (d*k*s) := by
  have p := mul_le_mul_of_nonneg_left (add_one_le_exp (d*k*s)) (sub_pos.mpr hd.2).le
  have q := mul_le_mul_of_nonneg_left (add_one_le_exp (d*k*s-k*s)) hd.1.le
  have bound : 1 ≤ exp (d*k*s)*oddsDen k d s := by
    unfold oddsDen
    rw [exp_sub,div_eq_mul_inv,← exp_neg] at q
    rw [show -(k*s) = -k*s by ring] at q
    linarith only [p,q]
  unfold coef
  apply (div_le_iff₀ (den_pos ⟨hd.1.le,hd.2⟩ k s)).2
  nlinarith only [mul_nonneg (sub_pos.mpr hd.2).le (sub_nonneg.mpr bound)]

/-- Positive cumulative-exposure barrier with hazard b*exp(b*s). -/
private noncomputable def acceleratedUpper {b c : ℝ} (hb : 0 < b) (hc : 2*b ≤ c^2)
    {a : ℝ → ℝ} (cap : ∀ s, 0 < s → a s ≤ b/2*exp (b*s)) : Upper c a := by
  let y := fun s : ℝ => exp (b*s)
  let e := fun s : ℝ => exp (1-y s)
  let H := fun s : ℝ => 1-e s
  let g := fun s : ℝ => b*y s
  let D := fun s : ℝ => g s*e s
  let F := fun s : ℝ => H s*D s-c^2*H s
  have dy (s : ℝ) : HasDerivAt y (g s) s := by
    simpa [y,g,mul_comm] using ((hasDerivAt_id s).const_mul b).exp
  have de (s : ℝ) : HasDerivAt e (-(g s)*e s) s := by
    simpa [e,mul_comm] using ((dy s).const_sub 1).exp
  have dh (s : ℝ) : HasDerivAt H (D s) s := by simpa [H,D] using (de s).const_sub 1
  have dg (s : ℝ) : HasDerivAt g (b*g s) s := (dy s).const_mul b
  have dD (s : ℝ) : HasDerivAt D ((b*g s)*e s+g s*(-(g s)*e s)) s :=
    (dg s).mul (de s)
  have he (s : ℝ) : 0 < e s := exp_pos _
  have hy (s : ℝ) : 0 < y s := exp_pos _
  have ye (s : ℝ) : y s*e s ≤ 1 := by
    have tang := mul_le_mul_of_nonneg_right (add_one_le_exp (y s-1)) (he s).le
    have canc : exp (y s-1)*e s=1 := by dsimp [e]; rw [← exp_add]; simp
    rw [canc] at tang
    linarith only [tang]
  have diff : Differentiable ℝ H := fun s => (dh s).differentiableAt
  refine ⟨H,F,?_,fun s _ => by dsimp [H]; linarith [he s],?_,⟨b,hb,?_⟩,
    diff.continuous.continuousOn,?_,?_⟩
  · intro s hs
    have gt : 1 < y s := one_lt_exp_iff.mpr (mul_pos hb hs)
    exact sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  · apply Monotone.monotoneOn
    apply monotone_of_deriv_nonneg diff
    intro s
    rw [(dh s).deriv]
    exact (mul_pos (mul_pos hb (hy s)) (he s)).le
  · intro s hs
    have hle (x : ℝ) : deriv H x ≤ b := by
      rw [(dh x).deriv]; dsimp [D,g]
      nlinarith only [mul_le_mul_of_nonneg_left (ye x) hb.le]
    have bound := (convex_univ (𝕜:=ℝ) (E:=ℝ)).image_sub_le_mul_sub_of_deriv_le
      diff.continuous.continuousOn diff.differentiableOn (fun x _ => hle x)
      0 (mem_univ _) s (mem_univ _) hs.le
    simpa [H,e,y] using bound
  · intro s _
    apply ((dh s).pow 2 |>.div_const 2).congr_deriv
    dsimp [F]; ring
  · intro s hs
    refine ⟨_,((dh s).mul (dD s)).sub ((dh s).const_mul (c^2)),?_⟩
    have y1 : 1 ≤ y s := (one_lt_exp_iff.mpr (mul_pos hb hs)).le
    have tangent := ye s
    have scalar : (2*y s-1)*e s ≤ y s := by
      have e1 : e s ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have aux := mul_nonneg (sub_nonneg.mpr y1) (sub_nonneg.mpr e1)
      linarith only [aux,tangent]
    have gres : (2*e s-1)*g s + (1-e s)*b - b ≤ 0 := by
      dsimp [g]
      nlinarith only [mul_le_mul_of_nonneg_left scalar hb.le]
    have sum := mul_nonpos_of_nonneg_of_nonpos (mul_pos hb (hy s)).le gres
    have acap := mul_le_mul_of_nonneg_left (cap s hs) (show 0 ≤ 2*b by linarith)
    change 2*b*a s ≤ 2*b*(b/2*y s) at acap
    have resid : (2*e s-1)*(g s)^2+(1-e s)*b*g s-2*b*g s+2*b*a s ≤ 0 := by
      dsimp [g] at sum ⊢; linarith only [sum,acap]
    have ag : a s ≤ g s := by
      have bound := cap s hs
      change a s ≤ b/2*y s at bound
      dsimp [g]; nlinarith only [bound,mul_pos hb (hy s)]
    have slack := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc) (sub_nonpos.mpr ag)
    have full : (2*e s-1)*(g s)^2+(1-e s)*b*g s-c^2*g s+c^2*a s ≤ 0 := by
      linarith only [resid,slack]
    have scaled := mul_nonpos_of_nonneg_of_nonpos (he s).le full
    dsimp only [H,D]
    linarith only [scaled]

/-- A wave at the linear speed for every nonzero, nonsaturated far-field density
and every positive degradation rate at most twice the proposed cutoff. -/
theorem all_density_plateau {d k : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) (hk : 0 < k)
    (bound : k ≤ 2*(1-d)/d) :
    2*sqrt (1-d) ∈ waveSpeeds k d ∧ minimalSpeed k d = 2*sqrt (1-d) := by
  have hv := sub_pos.mpr hd.2
  have hb : 0 < 2*(1-d) := by positivity
  have hc : 0 < 2*sqrt (1-d) := by positivity
  have square : (2*sqrt (1-d))^2=2*(2*(1-d)) := by
    rw [mul_pow,sq_sqrt hv.le]; ring
  have W : 2*sqrt (1-d) ∈ waveSpeeds k d := by
    apply upper_to_wave hc hk ⟨hd.1.le,hd.2⟩
    apply acceleratedUpper hb square.ge
    intro s hs
    have dle := (le_div_iff₀ hd.1).mp bound
    have cmp : d*k*s ≤ 2*(1-d)*s := by nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr dle)]
    simpa only [mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using
      (exponential_envelope (k:=k) (s:=s) hd).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr cmp) hv.le)
  exact ⟨W,le_antisymm (csInf_le ⟨0,fun _ hw => hw.1.le⟩ W) (leading_edge_floor hk hd)⟩

/-- The same certificate covers the whole upper ray of admissible speeds. -/
theorem all_wave_speeds {d k : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) (hk : 0 < k)
    (bound : k ≤ 2*(1-d)/d) : waveSpeeds k d = Ici (2*sqrt (1-d)) := by
  have hv := sub_pos.mpr hd.2
  have hb : 0 < 2*(1-d) := by positivity
  have hf : 0 < 2*sqrt (1-d) := by positivity
  ext c
  constructor
  · intro wave
    change 2*sqrt (1-d) ≤ c
    rw [← (all_density_plateau hd hk bound).2]
    exact csInf_le ⟨0,fun _ h => h.1.le⟩ wave
  · intro h
    change 2*sqrt (1-d) ≤ c at h
    have sq := mul_self_le_mul_self hf.le h
    have root := sq_sqrt hv.le
    have cc : 2*(2*(1-d)) ≤ c^2 := by nlinarith only [sq,root]
    apply upper_to_wave (hf.trans_le h) hk ⟨hd.1.le,hd.2⟩
    apply acceleratedUpper hb cc
    intro s hs
    have dle := (le_div_iff₀ hd.1).mp bound
    have cmp : d*k*s ≤ 2*(1-d)*s := by nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr dle)]
    simpa only [mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using
      (exponential_envelope (k:=k) (s:=s) hd).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr cmp) hv.le)

theorem all_density_transition {d : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) :
    ∃ T : ℝ, 2*(1-d)/d ≤ T ∧ ∀ k, 0 < k →
      (minimalSpeed k d = 2*sqrt (1-d) ↔ k ≤ T) := by
  have hk : 0 < 2*(1-d)/d := div_pos (mul_pos two_pos (sub_pos.mpr hd.2)) hd.1
  exact closed_transition hd hk (all_density_plateau hd hk le_rfl).2

end TumourInvasion
