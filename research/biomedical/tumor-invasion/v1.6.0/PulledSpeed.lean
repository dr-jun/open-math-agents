import SparseLimit

namespace TumourInvasion
open Real Set OMA.WaveSpeedProof OMA.S_arxiv_2107_11106

/-- A saturating exponential test profile for the cumulative-exposure equation. -/
private noncomputable def pulledUpper {c b : ℝ} (hb : 0 < b) (a : ℝ → ℝ)
    (hres : ∀ s, 0 < s → b^2*(2*exp (-b*s)-1)-c^2*b+c^2*a s ≤ 0) :
    Upper c a := by
  let e := fun s : ℝ => exp (-b*s)
  let h := fun s : ℝ => 1-e s
  have de (s : ℝ) : HasDerivAt e (-b*e s) s := by
    simpa [e,mul_comm] using ((hasDerivAt_id s).const_mul (-b)).exp
  have dh (s : ℝ) : HasDerivAt h (b*e s) s := by
    simpa [h] using (de s).const_sub 1
  let F := fun s : ℝ => h s*(b*e s)-c^2*h s
  refine ⟨h,F,fun s hs => sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith [mul_pos hb hs])),
    fun s _ => ?_, ?_, ⟨b,hb,fun s _ => ?_⟩,fun s _ => (dh s).continuousAt.continuousWithinAt,?_,?_⟩
  · unfold h e
    linarith [exp_pos (-b*s)]
  · intro x _ y _ hxy
    exact sub_le_sub_left (exp_le_exp.mpr (by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hxy)])) 1
  · unfold h e
    linarith [add_one_le_exp (-b*s)]
  · intro s _
    convert! ((dh s).pow 2).div_const 2 using 1
    simp [F]
    ring
  · intro s hs
    have hj := ((dh s).mul ((de s).const_mul b)).sub ((dh s).const_mul (c^2))
    refine ⟨_,hj,?_⟩
    have hsl := mul_nonpos_of_nonneg_of_nonpos (exp_pos (-b*s)).le (hres s hs)
    change e s * (b^2*(2*e s-1)-c^2*b+c^2*a s) ≤ 0 at hsl
    unfold h
    linarith only [hsl]

/-- The polynomial remaining after cancellation of the zero-exposure factor. -/
theorem plateau_polynomial {d t : ℝ} (hd : 0 ≤ d) (hcap : d ≤ 16/25) :
    d*(1+t) ≤ 2*(1-d+d*t^2) := by
  nlinarith only [mul_nonneg hd (sq_nonneg (t-1/4)), hcap]

/-- At k = 4(1-d) the ECM coefficient is a rational function of exp(-2(1-d)s). -/
private theorem plateau_coef {d s : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) (hcap : d ≤ 16/25)
    (hs : 0 < s) :
    coef (4*(1-d)) d s ≤ (1-d)*(3-2*exp (-(2*(1-d))*s)) := by
  let t := exp (-(2*(1-d))*s)
  have hpos := sub_pos.mpr hd.2
  have ht : t ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_pos hpos hs])
  have hden : 0 < 1-d+d*t^2 := add_pos_of_pos_of_nonneg hpos (mul_nonneg hd.1.le (sq_nonneg _))
  have hexp : exp (-(4*(1-d))*s) = t^2 := by
    rw [show -(4*(1-d))*s = -(2*(1-d))*s + -(2*(1-d))*s by ring, exp_add]
    dsimp [t]; ring
  unfold coef oddsDen
  rw [hexp,div_le_iff₀ hden]
  change 1-d ≤ (1-d)*(3-2*t)*(1-d+d*t^2)
  have proof := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (plateau_polynomial (t:=t) hd.1.le hcap))
  have bound : 1 ≤ (3-2*t)*(1-d+d*t^2) := by linarith only [proof]
  nlinarith only [mul_nonneg hpos.le (sub_nonneg.mpr bound)]

/-- Exact minimum for a continuum of densities and degradation rates.
The first conjunct constructs a wave at that speed. -/
theorem pulled_speed {d k : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) (hcap : d ≤ 16/25)
    (hk : 0 < k) (hkc : k ≤ 4*(1-d)) :
    2*sqrt (1-d) ∈ waveSpeeds k d ∧ minimalSpeed k d = 2*sqrt (1-d) := by
  let c := 2*sqrt (1-d)
  let b := 2*(1-d)
  have hb : 0 < b := by dsimp [b]; linarith [hd.2]
  have hc : 0 < c := mul_pos (by norm_num) (sqrt_pos.mpr (sub_pos.mpr hd.2))
  have hc2 : c^2 = 4*(1-d) := by dsimp [c]; rw [mul_pow,sq_sqrt (sub_nonneg.mpr hd.2.le)]; ring
  have W : c ∈ waveSpeeds k d := by
    apply upper_to_wave hc hk ⟨hd.1.le,hd.2⟩
    apply pulledUpper hb
    intro s hs
    have hA := (coef_mono_rate (d:=d) ⟨hd.1.le,hd.2⟩ hkc hs.le).trans (plateau_coef hd hcap hs)
    have R := mul_le_mul_of_nonneg_left hA (sq_nonneg c)
    rw [hc2] at R ⊢
    dsimp [b]
    linarith only [R]
  exact ⟨W,le_antisymm (csInf_le ⟨0,fun _ hw => hw.1.le⟩ W) (leading_edge_floor hk hd)⟩

/-- A counterexample to the strict inequality proposed immediately after Conjecture 1. -/
theorem strict_excess_counterexample :
    ∃ d ∈ Ioo (0:ℝ) 1, ∃ k : ℝ, 0 < k ∧ (1-d)/d < k ∧
      2*sqrt (1-d) ∈ waveSpeeds k d ∧ minimalSpeed k d = 2*sqrt (1-d) := by
  refine ⟨1/2,⟨by norm_num,by norm_num⟩,2,by norm_num,by norm_num,?_⟩
  exact pulled_speed ⟨by norm_num,by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)

open Filter
open scoped Topology

/-- A finite threshold exists. Its endpoint is left open in this statement. -/
theorem plateau_transition {d : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) (hcap : d ≤ 16/25) :
    ∃ kcrit : ℝ, 4*(1-d) ≤ kcrit ∧
      (∀ k, 0 < k → k < kcrit → minimalSpeed k d = 2*sqrt (1-d)) ∧
      (∀ k, kcrit < k → 2*sqrt (1-d) < minimalSpeed k d) := by
  let floor := 2*sqrt (1-d)
  let S := {k : ℝ | 0 < k ∧ minimalSpeed k d = floor}
  have pos : 0 < 4*(1-d) := by linarith [hd.2]
  have member : 4*(1-d) ∈ S := ⟨pos,(pulled_speed hd hcap pos le_rfl).2⟩
  have ne : S.Nonempty := ⟨_,member⟩
  have gap : floor < 2 := by
    have hs : sqrt (1-d) < 1 := (Real.sqrt_lt' one_pos).2 (by linarith [hd.1])
    dsimp [floor]; linarith
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((speed_limit hd.1 hd.2).eventually (eventually_gt_nhds gap))
  have upper : BddAbove S := by
    refine ⟨B,fun k hk => ?_⟩
    by_contra! hn
    exact (ne_of_gt (hB k hn.le)) hk.2
  have bound := le_csSup upper member
  refine ⟨sSup S,bound,?_,?_⟩
  · intro k hk hcrit
    obtain ⟨r,hr,hkr⟩ := exists_lt_of_lt_csSup ne hcrit
    have mono := OMA.WaveSpeedProof.entire_statement.1 d ⟨hd.1.le,hd.2⟩ hk hr.1 hkr.le
    exact le_antisymm (mono.trans_eq hr.2) (leading_edge_floor hk hd)
  · intro k hcrit
    have hk := pos.trans_le (bound.trans hcrit.le)
    refine lt_of_le_of_ne (leading_edge_floor hk hd) ?_
    intro heq
    exact (not_le_of_gt hcrit) (le_csSup upper (show k ∈ S from ⟨hk,heq.symm⟩))

end TumourInvasion
