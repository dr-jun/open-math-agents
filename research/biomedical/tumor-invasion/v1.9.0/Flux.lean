import WaveConstruction

namespace DenseMatrix
open Set Filter Real OMA.WaveSpeedProof OMA.S_arxiv_2107_11106
open scoped Topology

/-- Quantitative conclusions in the exposure coordinate. The coordinate
calculation follows MattGaiser's wave_to_upper in the accompanying source. -/
theorem exposure_flux {κ d c : ℝ} (hd : d ∈ Ico (0:ℝ) 1) (h : c ∈ waveSpeeds κ d) :
    ∃ N F : ℝ → ℝ, ∀ s, 0 < s →
      N s ≤ c^2*s ∧ F s ≤ 0 ∧ -c^2 ≤ F s ∧
      HasDerivAt F (-c^2*coef κ d s*(1-N s)) s := by
  obtain ⟨w⟩ := old_of_speed h
  obtain ⟨ch,dS⟩ := old_chart w hd.2
  let N := fun s => w.n (ch.time s)
  let M := fun s => w.m (ch.time s)
  let Z := fun s => -c*w.p (ch.time s)
  let F := fun s => Z s-c^2*N s
  have hn s : 0 < N s := w.positive _
  have hm s : M s < 1 := (w.mf _).trans_lt hd.2
  have dt s (hs : 0 < s) : HasDerivAt ch.time (-c/N s) s := by
    have H := ch.time_deriv hs (dS (ch.time s)) (div_ne_zero (neg_ne_zero.mpr (hn s).ne') w.dc.ne')
    convert! H using 1
    simp [N,neg_div]
  have dN s (hs : 0 < s) : HasDerivAt N (Z s/N s) s := by
    convert! (w.dn (ch.time s)).comp s (dt s hs) using 1
    dsimp [Z]
    ring
  have dM s (hs : 0 < s) : HasDerivAt M (-κ*M s*(1-M s)) s := by
    have H := (w.dm (ch.time s)).comp s (dt s hs)
    convert! H using 1
    have hn0 : w.n (ch.time s) ≠ 0 := (hn s).ne'
    dsimp [M,N]
    field_simp [hn0,w.dc.ne']
  have hn0 : Tendsto N (𝓝[>] (0:ℝ)) (𝓝 0) := w.nEnd.comp ch.time_zero
  have hM0 : Tendsto M (𝓝[>] (0:ℝ)) (𝓝 d) := w.mEnd.comp ch.time_zero
  have Mcoef s (hs : 0 < s) := logistic_identification hd (fun t _ => hm t) hM0 dM hs
  have dF s (hs : 0 < s) : HasDerivAt F (-c^2*coef κ d s*(1-N s)) s := by
    have H := (((w.dp (ch.time s)).comp s (dt s hs)).const_mul (-c)).sub ((dN s hs).const_mul (c^2))
    convert! H using 1
    rw [← Mcoef s hs]
    have hn' : w.n (ch.time s) ≠ 0 := (hn s).ne'
    dsimp [M,N,Z]
    field_simp [hn']; ring
  have Fzero : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [F,Z,Function.comp_def] using ((w.pEnd.comp ch.time_zero).const_mul (-c)).sub (hn0.const_mul (c^2))
  have Fdown : AntitoneOn F (Ioi 0) := decreases_on fun s hs => ⟨_,dF s hs,
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg c)) (coef_range hd s).1)
      (sub_nonneg.mpr (w.small _).le)⟩
  have dBound s (hs : 0 < s) : Z s/N s ≤ c^2 := by
    have H := front_upper Fdown Fzero hs
    change Z s-c^2*N s ≤ 0 at H
    exact (div_le_iff₀ (hn s)).mpr (by linarith)
  have linear : AntitoneOn (fun t => N t-c^2*t) (Ioi 0) := decreases_on (fun t ht =>
    ⟨_,(dN t ht).sub ((hasDerivAt_id t).const_mul (c^2)),by simpa using sub_nonpos.mpr (dBound t ht)⟩)
  have frontN : Tendsto (fun t => N t-c^2*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := continuous_id.continuousWithinAt
    simpa using hn0.sub (hi.const_mul (c^2))
  refine ⟨N,F,fun s hs => ⟨sub_nonpos.mp (front_upper linear frontN hs),
    front_upper Fdown Fzero hs,?_,dF s hs⟩⟩
  have Zpos : 0 ≤ Z s := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr w.dc.le) (w.falling _).le
  dsimp [F]
  nlinarith only [Zpos,mul_nonneg (sq_nonneg c) (sub_nonneg.mpr (w.small (ch.time s)).le)]

end DenseMatrix
