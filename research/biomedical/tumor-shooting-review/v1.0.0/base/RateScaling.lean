import PulledSpeed

namespace TumourInvasion
open Real Set OMA.WaveSpeedProof OMA.S_arxiv_2107_11106
open scoped Topology

/-- If the new coefficient is at most r times the old coefficient at r*s,
rescale H to H(r*s) and its flux F to r*F(r*s). -/
private noncomputable def dilateUpper {c : ℝ} {a b : ℝ → ℝ} (p : Upper c a)
    {r : ℝ} (hr : 0 < r) (hcoef : ∀ s, 0 < s → b s ≤ r*a (r*s)) :
    Upper (sqrt r*c) b := by
  let H := fun s : ℝ => p.H (r*s)
  let F := fun s : ℝ => r*p.F (r*s)
  have hq : (sqrt r*c)^2 = r*c^2 := by rw [mul_pow,sq_sqrt hr.le]
  have scale (s : ℝ) : HasDerivAt (fun t : ℝ => r*t) r s := by simpa using (hasDerivAt_id s).const_mul r
  refine ⟨H,F,fun s hs => p.pos _ (mul_pos hr hs),fun s hs => p.ltOne _ (mul_pos hr hs),
    fun x hx y hy hxy => p.mono (mul_pos hr hx) (mul_pos hr hy) (mul_le_mul_of_nonneg_left hxy hr.le),
    ?_,?_,?_,?_⟩
  · obtain ⟨C,hC,hlin⟩ := p.linBound
    exact ⟨C*r,mul_pos hC hr,fun s hs => by simpa [H,mul_assoc] using hlin (r*s) (mul_pos hr hs)⟩
  · intro s hs
    exact ((p.cont.continuousAt (Ioi_mem_nhds (mul_pos hr hs))).comp (scale s).continuousAt).continuousWithinAt
  · intro s hs
    apply ((p.derivU _ (mul_pos hr hs)).comp s (scale s)).congr_deriv
    rw [hq]; dsimp [H,F]; ring
  · intro s hs
    obtain ⟨j,dj,hj⟩ := p.derivF _ (mul_pos hr hs)
    refine ⟨_,(dj.comp s (scale s)).const_mul r,?_⟩
    rw [hq]; dsimp [H]
    have cut := mul_le_mul_of_nonneg_right (hcoef s hs)
      (mul_nonneg (mul_nonneg hr.le (sq_nonneg c)) (sub_nonneg.mpr (p.ltOne _ (mul_pos hr hs)).le))
    nlinarith only [cut,mul_le_mul_of_nonneg_left hj (sq_nonneg r)]

/-- Each original wave yields a wave at the rescaled speed under the stated
coefficient comparison. Both rates and densities may change. -/
theorem compare_wave {k l d e c r : ℝ} (hl : 0 < l)
    (hd : d ∈ Ico (0:ℝ) 1) (he : e ∈ Ico (0:ℝ) 1) (hr : 0 < r)
    (hcoef : ∀ s, 0 < s → coef l e s ≤ r*coef k d (r*s)) (hw : c ∈ waveSpeeds k d) :
    sqrt r*c ∈ waveSpeeds l e := by
  obtain ⟨p⟩ := wave_to_upper hd hw
  exact upper_to_wave (mul_pos (sqrt_pos.mpr hr) hw.1) hl he (dilateUpper p hr hcoef)

theorem compare_minimum {k l d e r : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hd : d ∈ Ico (0:ℝ) 1) (he : e ∈ Ico (0:ℝ) 1) (hr : 0 < r)
    (hcoef : ∀ s, 0 < s → coef l e s ≤ r*coef k d (r*s)) :
    minimalSpeed l e ≤ sqrt r*minimalSpeed k d := by
  have lower : minimalSpeed l e / sqrt r ≤ minimalSpeed k d := by
    apply le_csInf (speeds_nonempty hk hd)
    intro c hc
    have w := compare_wave hl hd he hr hcoef hc
    have h := csInf_le (show BddBelow (waveSpeeds l e) from ⟨0,fun _ h => h.1.le⟩) w
    exact (div_le_iff₀ (sqrt_pos.mpr hr)).2 (by simpa [minimalSpeed,mul_comm] using h)
  simpa [mul_comm] using (div_le_iff₀ (sqrt_pos.mpr hr)).mp lower

/-- Square-root bound on the response to an increased degradation rate. -/
theorem rate_ratio {k l d : ℝ} (hk : 0 < k) (hkl : k ≤ l) (hd : d ∈ Ico (0:ℝ) 1) :
    minimalSpeed k d ≤ minimalSpeed l d ∧ minimalSpeed l d ≤ sqrt (l/k)*minimalSpeed k d := by
  have hl := hk.trans_le hkl
  refine ⟨entire_statement.1 d hd hk hl hkl,compare_minimum hk hl hd hd (div_pos hl hk) ?_⟩
  intro s _
  have eq : coef k d (l/k*s) = coef l d s := by
    unfold coef oddsDen; rw [show -k*(l/k*s) = -l*s by field_simp]
  rw [eq]
  exact le_mul_of_one_le_left (coef_range hd s).1 (by rwa [le_div_iff₀ hk,one_mul])

/-- Joint comparison, with any r dominating 1, both rate and diffusivity ratios. -/
theorem joint_response {k l d e r : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hd : d ∈ Ico (0:ℝ) 1) (he : e ∈ Ico (0:ℝ) 1)
    (hr1 : 1 ≤ r) (hrate : l ≤ r*k) (hdiff : 1-e ≤ r*(1-d)) :
    minimalSpeed l e ≤ sqrt r*minimalSpeed k d := by
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  refine compare_minimum hk hl hd he hr ?_
  intro s hs
  have rate := coef_mono_rate he hrate hs.le
  have density : coef (r*k) e s ≤ r*coef (r*k) d s := by
    rcases le_total e d with hed|hde
    · have hp := sub_pos.mpr hd.2
      have exp1 := exp_le_one_iff.mpr (show -(r*k)*s ≤ 0 by nlinarith [mul_pos (mul_pos hr hk) hs])
      have denom : oddsDen (r*k) d s ≤ oddsDen (r*k) e s := by
        unfold oddsDen; nlinarith only [mul_nonneg (sub_nonneg.mpr hed) (sub_nonneg.mpr exp1)]
      have cmp : coef (r*k) e s ≤ (1-e)/(1-d)*coef (r*k) d s := by
        unfold coef; rw [div_mul_div_cancel₀ hp.ne']
        exact div_le_div_of_nonneg_left (sub_pos.mpr he.2).le (den_pos hd _ s) denom
      exact cmp.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).2 hdiff) (coef_range hd s).1)
    · exact (coef_anti_density hd he hde (r*k) s).trans
        (le_mul_of_one_le_left (coef_range hd s).1 hr1)
  have eq : coef (r*k) d s = coef k d (r*s) := by
    unfold coef oddsDen; rw [show -(r*k)*s = -k*(r*s) by ring]
  exact rate.trans (by simpa only [eq] using density)

/-- Response to lowering ECM density, also relative to the leading-edge speed. -/
theorem density_ratio {k d e : ℝ} (hk : 0 < k) (hd : d ∈ Ico (0:ℝ) 1)
    (he : e ∈ Ico (0:ℝ) 1) (hed : e ≤ d) :
    minimalSpeed k d ≤ minimalSpeed k e ∧
    minimalSpeed k e ≤ sqrt ((1-e)/(1-d))*minimalSpeed k d := by
  have hp := sub_pos.mpr hd.2
  have hr1 : 1 ≤ (1-e)/(1-d) := (one_le_div hp).2 (sub_le_sub_left hed 1)
  exact ⟨entire_statement.2 k hk he hd hed,joint_response hk hk hd he hr1
    (le_mul_of_one_le_left hk.le hr1) (by rw [div_mul_cancel₀ _ hp.ne'])⟩

/-- A speed determined by the leading edge remains so at any smaller positive
density and any smaller positive degradation rate. -/
theorem pulled_inherited {k l d e : ℝ} (hl : 0 < l) (hlk : l ≤ k)
    (hd : d ∈ Ioo (0:ℝ) 1) (he : e ∈ Ioo (0:ℝ) 1) (hed : e ≤ d)
    (pulled : minimalSpeed k d = 2*sqrt (1-d)) : minimalSpeed l e = 2*sqrt (1-e) := by
  have hk := hl.trans_le hlk
  have H := (density_ratio hk ⟨hd.1.le,hd.2⟩ ⟨he.1.le,he.2⟩ hed).2
  rw [pulled, sqrt_div (sub_pos.mpr he.2).le] at H
  have simpl : sqrt (1-e)/sqrt (1-d)*(2*sqrt (1-d)) = 2*sqrt (1-e) := by
    field_simp [(sqrt_pos.mpr (sub_pos.mpr hd.2)).ne']
  rw [simpl] at H
  exact le_antisymm ((entire_statement.1 e ⟨he.1.le,he.2⟩ hl hk hlk).trans H) (leading_edge_floor hl he)

private theorem rate_linear {k l d : ℝ} (hk : 0 < k) (hkl : k ≤ l) (hd : d ∈ Ico (0:ℝ) 1) :
    minimalSpeed k d ≤ minimalSpeed l d ∧ k*minimalSpeed l d ≤ l*minimalSpeed k d := by
  obtain ⟨lo,up⟩ := rate_ratio hk hkl hd
  have ratio1 : 1 ≤ l/k := by rwa [le_div_iff₀ hk,one_mul]
  have root1 : 1 ≤ sqrt (l/k) := Real.one_le_sqrt.mpr ratio1
  have sq := sq_sqrt (lt_of_lt_of_le zero_lt_one ratio1).le
  have prod := mul_nonneg (sqrt_nonneg (l/k)) (sub_nonneg.mpr root1)
  have rootle : sqrt (l/k) ≤ l/k := by nlinarith only [sq,prod]
  have pos : 0 ≤ minimalSpeed k d := le_csInf (speeds_nonempty hk hd) (fun _ w => w.1.le)
  have h := mul_le_mul_of_nonneg_right (up.trans (mul_le_mul_of_nonneg_right rootle pos)) hk.le
  field_simp [hk.ne'] at h
  exact ⟨lo,by linarith⟩

/-- The plateau found in PulledSpeed includes its upper endpoint. -/
theorem closed_transition {d k₀ : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) (hk₀ : 0 < k₀)
    (flat : minimalSpeed k₀ d = 2*sqrt (1-d)) :
    ∃ T : ℝ, k₀ ≤ T ∧ ∀ k, 0 < k →
      (minimalSpeed k d = 2*sqrt (1-d) ↔ k ≤ T) := by
  obtain ⟨T,lower,below,above⟩ := transition_from_speed hd hk₀ flat
  let f := 2*sqrt (1-d)
  have hf : 0 < f := mul_pos (by norm_num) (sqrt_pos.mpr (sub_pos.mpr hd.2))
  have hT : 0 < T := hk₀.trans_le lower
  have atT : minimalSpeed T d = f := by
    apply le_antisymm _ (leading_edge_floor hT hd)
    by_contra! h
    let c := minimalSpeed T d
    have hc : 0 < c := hf.trans h
    let k := T*(c+f)/(2*c)
    have kpos : 0 < k := by dsimp [k]; positivity
    have klt : k < T := by
      dsimp [k]; apply (div_lt_iff₀ (by positivity)).2
      nlinarith only [mul_pos hT (sub_pos.mpr h)]
    have hbound := (rate_linear kpos klt.le ⟨hd.1.le,hd.2⟩).2
    rw [below k kpos klt] at hbound
    change k*c ≤ T*f at hbound
    dsimp [k] at hbound
    field_simp [hc.ne'] at hbound
    change f < c at h
    linarith only [hbound,h]
  refine ⟨T,lower,fun k hk => ⟨?_,?_⟩⟩
  · intro eq
    by_contra! gt
    exact (ne_of_gt (above k gt)) eq
  · intro le
    rcases lt_or_eq_of_le le with lt|rfl
    · exact below k hk lt
    · exact atT

/-- For every density up to two thirds there is a finite closed plateau, and
its right endpoint strictly exceeds the threshold proposed after Eq. (3.24). -/
theorem sparse_closed_transition {d : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) (hcap : d ≤ 2/3) :
    ∃ T : ℝ, (1-d)/d < T ∧ 4*(1-d)^2/d ≤ T ∧ ∀ k, 0 < k →
      (minimalSpeed k d = 2*sqrt (1-d) ↔ k ≤ T) := by
  have hp := sub_pos.mpr hd.2
  have hpos : 0 < 4*(1-d)^2/d := div_pos (mul_pos (by norm_num) (sq_pos_of_pos hp)) hd.1
  obtain ⟨T,lower,range⟩ := closed_transition hd hpos (sparse_plateau hd hcap hpos le_rfl).2
  have large : 1 < 4*(1-d) := by linarith
  have gap : (1-d)/d < 4*(1-d)^2/d := by
    apply div_lt_div_of_pos_right _ hd.1
    nlinarith only [mul_pos hp (sub_pos.mpr large)]
  exact ⟨T,gap.trans_le lower,lower,range⟩

end TumourInvasion
