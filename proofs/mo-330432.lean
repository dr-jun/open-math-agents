import OMAStatements.S_mo_330432

namespace OMA.P_mo_330432

open Filter MeasureTheory intervalIntegral
open scoped Topology

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {V V' : ℝ → ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt V (V' t) t)
    (hnonpos : ∀ t ≥ 0, V' t ≤ 0) :
    AntitoneOn V (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    exact (hderiv t ht0).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    rw [(hderiv t ht0).deriv]
    exact hnonpos t ht0

private lemma monotoneOn_Ici_of_hasDerivAt_nonneg {V V' : ℝ → ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt V (V' t) t)
    (hnonneg : ∀ t ≥ 0, 0 ≤ V' t) :
    MonotoneOn V (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    exact (hderiv t ht0).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    rw [(hderiv t ht0).deriv]
    exact hnonneg t ht0

private lemma barbalat {V h : ℝ → ℝ}
    (hV0 : ∀ t ≥ 0, 0 ≤ V t)
    (hh0 : ∀ t ≥ 0, 0 ≤ h t)
    (hderiv : ∀ t ≥ 0, HasDerivAt V (-h t) t)
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ s ≥ 0, ∀ t ≥ 0, |s - t| ≤ δ → |h s - h t| ≤ ε) :
    Tendsto h atTop (𝓝 0) := by
  have hanti : AntitoneOn V (Set.Ici 0) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos hderiv (fun t ht => neg_nonpos.mpr (hh0 t ht))
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  obtain ⟨δ, hδpos, hδ⟩ := huc (ε / 2) (by positivity)
  have hstep : ∀ N : ℝ, 0 ≤ N → ∃ t ≥ N, ε ≤ h t := by
    intro N hN
    obtain ⟨t, htN, htε⟩ := hnot N
    have ht0 : 0 ≤ t := le_trans hN htN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hh0 t ht0)] at htε
    exact ⟨t, htN, htε⟩
  have hdrop : ∀ t ≥ 0, ε ≤ h t → V (t + δ) ≤ V t - (ε / 2) * δ := by
    intro t ht0 hht
    have hlt : t < t + δ := by linarith
    have hcont : ContinuousOn V (Set.Icc t (t + δ)) := fun s hs =>
      (hderiv s (le_trans ht0 hs.1)).continuousAt.continuousWithinAt
    have hd : ∀ s ∈ Set.Ioo t (t + δ), HasDerivAt V (-h s) s := fun s hs =>
      hderiv s (le_trans ht0 (le_of_lt hs.1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope V (fun s => -h s) hlt hcont hd
    have hdist : |c - t| ≤ δ := by
      rw [abs_of_nonneg (by linarith [hc.1])]
      linarith [hc.2]
    have hhc_diff : |h c - h t| ≤ ε / 2 :=
      hδ c (le_trans ht0 (le_of_lt hc.1)) t ht0 hdist
    have hhc : ε / 2 ≤ h c := by
      have := (abs_le.mp hhc_diff).1
      linarith
    have hdiv : (V (t + δ) - V t) / δ = -h c := by
      simpa [add_sub_cancel_left] using hslope.symm
    have hmul : V (t + δ) - V t = -h c * δ := by
      field_simp [ne_of_gt hδpos] at hdiv
      linarith
    nlinarith
  have hchain : ∀ k : ℕ, ∃ t : ℝ, 0 ≤ t ∧ V (t + δ) ≤ V 0 - ((k + 1 : ℕ) : ℝ) * ((ε / 2) * δ) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨t0, ht0, hh0'⟩ := hstep 0 le_rfl
      have hle0 : V t0 ≤ V 0 := hanti (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht0 ht0
      have hd0 : V (t0 + δ) ≤ V t0 - (ε / 2) * δ := hdrop t0 ht0 hh0'
      refine ⟨t0, ht0, ?_⟩
      push_cast
      linarith
    | succ k ih =>
      obtain ⟨tk, htk0, hVk⟩ := ih
      have hprev0 : 0 ≤ tk + δ := by linarith
      obtain ⟨tk1, hge, hhk1⟩ := hstep (tk + δ) hprev0
      have htk10 : 0 ≤ tk1 := le_trans hprev0 hge
      have hle1 : V tk1 ≤ V (tk + δ) := hanti hprev0 htk10 hge
      have hd1 : V (tk1 + δ) ≤ V tk1 - (ε / 2) * δ := hdrop tk1 htk10 hhk1
      refine ⟨tk1, htk10, ?_⟩
      push_cast at hVk ⊢
      linarith
  have hstep_pos : 0 < (ε / 2) * δ := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (V 0 / ((ε / 2) * δ))
  have hk_mul : V 0 < (k : ℝ) * ((ε / 2) * δ) := (div_lt_iff₀ hstep_pos).mp hk
  obtain ⟨tk, htk0, hb⟩ := hchain k
  have hk1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
  have hmul : (k : ℝ) * ((ε / 2) * δ) < ((k + 1 : ℕ) : ℝ) * ((ε / 2) * δ) :=
    mul_lt_mul_of_pos_right hk1 hstep_pos
  have hnonneg : 0 ≤ V (tk + δ) := hV0 _ (by linarith)
  linarith

private lemma log_lyap_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ u - 1 - Real.log u := by
  linarith [Real.log_le_sub_one_of_pos hu]

private lemma log_lyap_bounds {u C : ℝ} (hu : 0 < u) (hC : u - 1 - Real.log u ≤ C) :
    Real.exp (-(C + 1)) ≤ u ∧ u ≤ 2 * (C + 1) := by
  constructor
  · have h1 : -(C + 1) ≤ Real.log u := by linarith
    calc Real.exp (-(C + 1)) ≤ Real.exp (Real.log u) := Real.exp_le_exp.mpr h1
      _ = u := Real.exp_log hu
  · have hlog2 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    have hlog_half : Real.log (u / 2) ≤ u / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlogu : Real.log u = Real.log (u / 2) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      ring_nf
    linarith

private lemma lipschitz_Ici_of_hasDerivAt_bound {g g' : ℝ → ℝ} {K : ℝ} (_hK : 0 ≤ K)
    (hderiv : ∀ t ≥ 0, HasDerivAt g (g' t) t)
    (hbd : ∀ t ≥ 0, |g' t| ≤ K) :
    ∀ s ≥ 0, ∀ t ≥ 0, |g s - g t| ≤ K * |s - t| := by
  have hle : ∀ s t : ℝ, 0 ≤ s → s ≤ t → |g t - g s| ≤ K * (t - s) := by
    intro s t hs hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    · have hcont : ContinuousOn g (Set.Icc s t) := fun r hr =>
        (hderiv r (le_trans hs hr.1)).continuousAt.continuousWithinAt
      have hd : ∀ r ∈ Set.Ioo s t, HasDerivAt g (g' r) r := fun r hr =>
        hderiv r (le_trans hs (le_of_lt hr.1))
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hd
      have hts : 0 < t - s := sub_pos.mpr hlt
      have heq : g t - g s = g' c * (t - s) := by
        have := hslope.symm
        field_simp [ne_of_gt hts] at this
        linarith
      rw [heq, abs_mul, abs_of_pos hts]
      exact mul_le_mul_of_nonneg_right (hbd c (le_trans hs (le_of_lt hc.1))) (le_of_lt hts)
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm (g s) (g t), abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hle s t hs hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hle t s ht hts

private lemma tendsto_of_strictMono_prod_tendsto_zero {f x : ℝ → ℝ} {xs : ℝ}
    (hxs : 0 < xs) (hfmono : StrictMonoOn f (Set.Ioi 0))
    (hxpos : ∀ t ≥ 0, 0 < x t)
    (htend : Tendsto (fun t => (f (x t) - f xs) * (x t - xs)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 xs) := by
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε
  set ε' := min ε (xs / 2)
  have hε'pos : 0 < ε' := lt_min hε (by positivity)
  have hlo_pos : 0 < xs - ε' := by
    have : ε' ≤ xs / 2 := min_le_right _ _
    linarith
  have hhi_pos : 0 < xs + ε' := by linarith
  have hhi_gt : xs < xs + ε' := by linarith
  have hlo_lt : xs - ε' < xs := by linarith
  have hfhi : 0 < f (xs + ε') - f xs :=
    sub_pos.mpr (hfmono (Set.mem_Ioi.mpr hxs) (Set.mem_Ioi.mpr hhi_pos) hhi_gt)
  have hflo : 0 < f xs - f (xs - ε') :=
    sub_pos.mpr (hfmono (Set.mem_Ioi.mpr hlo_pos) (Set.mem_Ioi.mpr hxs) hlo_lt)
  set η := min (ε' * (f (xs + ε') - f xs)) (ε' * (f xs - f (xs - ε')))
  have hηpos : 0 < η := lt_min (mul_pos hε'pos hfhi) (mul_pos hε'pos hflo)
  obtain ⟨N, hN⟩ := htend η hηpos
  refine ⟨max N 0, fun t ht => ?_⟩
  have htN : N ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have hprod := hN t htN
  rw [Real.dist_eq, sub_zero] at hprod
  have hprod_lt : (f (x t) - f xs) * (x t - xs) < η :=
    lt_of_le_of_lt (le_abs_self _) hprod
  rw [Real.dist_eq]
  have hlt1 : x t - xs < ε' := by
    by_contra hge
    push Not at hge
    have hfx : f (xs + ε') ≤ f (x t) :=
      hfmono.monotoneOn (Set.mem_Ioi.mpr hhi_pos) (Set.mem_Ioi.mpr (hxpos t ht0)) (by linarith)
    have h1 : ε' * (f (xs + ε') - f xs) ≤ (f (x t) - f xs) * (x t - xs) := by nlinarith
    have h2 : η ≤ ε' * (f (xs + ε') - f xs) := min_le_left _ _
    linarith
  have hlt2 : -(ε') < x t - xs := by
    by_contra hle
    push Not at hle
    have hfx : f (x t) ≤ f (xs - ε') :=
      hfmono.monotoneOn (Set.mem_Ioi.mpr (hxpos t ht0)) (Set.mem_Ioi.mpr hlo_pos) (by linarith)
    have h1 : ε' * (f xs - f (xs - ε')) ≤ (f (x t) - f xs) * (x t - xs) := by nlinarith
    have h2 : η ≤ ε' * (f xs - f (xs - ε')) := min_le_right _ _
    linarith
  have habs : |x t - xs| < ε' := abs_lt.mpr ⟨hlt2, hlt1⟩
  exact lt_of_lt_of_le habs (min_le_left _ _)

private lemma integral_f_sub_nonneg {f : ℝ → ℝ} {x2s w : ℝ}
    (hx2s : 0 < x2s) (hw : 0 < w)
    (hfmono : StrictMonoOn f (Set.Ioi 0)) :
    0 ≤ ∫ s in x2s..w, (f s - f x2s) := by
  rcases le_total x2s w with hle | hge
  · refine intervalIntegral.integral_nonneg hle fun s hs => ?_
    have hspos : 0 < s := lt_of_lt_of_le hx2s hs.1
    exact sub_nonneg.mpr (hfmono.monotoneOn (Set.mem_Ioi.mpr hx2s) (Set.mem_Ioi.mpr hspos) hs.1)
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hge fun s hs => ?_
    have hspos : 0 < s := lt_of_lt_of_le hw hs.1
    have : f s ≤ f x2s := hfmono.monotoneOn (Set.mem_Ioi.mpr hspos) (Set.mem_Ioi.mpr hx2s) hs.2
    linarith

private lemma part1_unique {a b c : ℝ} {f : ℝ → ℝ} {x1s x2s : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hx1s : 0 < x1s) (hx2s : 0 < x2s)
    (hfmono : StrictMonoOn f (Set.Ioi 0)) (hfpos : ∀ r > 0, 0 < f r)
    (heq1 : a - f x2s * x1s = 0) (heq2 : b * x1s - c * x2s = 0) :
    ∀ y1 y2 : ℝ, 0 < y1 → 0 < y2 → a - f y2 * y1 = 0 → b * y1 - c * y2 = 0 →
      y1 = x1s ∧ y2 = x2s := by
  intro y1 y2 hy1 hy2 h1 h2
  have hy2eq : y2 = b / c * y1 := by
    field_simp [ne_of_gt hc]
    linarith
  have hx2eq : x2s = b / c * x1s := by
    field_simp [ne_of_gt hc]
    linarith
  have heq : f y2 * y1 = f x2s * x1s := by linarith
  have hsame : y1 = x1s := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2lt : y2 < x2s := by
        rw [hy2eq, hx2eq]
        exact mul_lt_mul_of_pos_left hlt (div_pos hb hc)
      have hflt : f y2 < f x2s := hfmono (Set.mem_Ioi.mpr hy2) (Set.mem_Ioi.mpr hx2s) h2lt
      have hprod : f y2 * y1 < f x2s * x1s :=
        mul_lt_mul hflt (le_of_lt hlt) hy1 (le_of_lt (hfpos x2s hx2s))
      linarith
    · have h2gt : x2s < y2 := by
        rw [hy2eq, hx2eq]
        exact mul_lt_mul_of_pos_left hgt (div_pos hb hc)
      have hfgt : f x2s < f y2 := hfmono (Set.mem_Ioi.mpr hx2s) (Set.mem_Ioi.mpr hy2) h2gt
      have hprod : f x2s * x1s < f y2 * y1 :=
        mul_lt_mul hfgt (le_of_lt hgt) hx1s (le_of_lt (hfpos y2 hy2))
      linarith
  refine ⟨hsame, ?_⟩
  rw [hy2eq, hx2eq, hsame]

private lemma mono_prod_nonneg {f : ℝ → ℝ} {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hfmono : StrictMonoOn f (Set.Ioi 0)) :
    0 ≤ (f u - f v) * (u - v) := by
  rcases le_total v u with hle | hge
  · have hfle : f v ≤ f u := hfmono.monotoneOn (Set.mem_Ioi.mpr hv) (Set.mem_Ioi.mpr hu) hle
    exact mul_nonneg (sub_nonneg.mpr hfle) (sub_nonneg.mpr hle)
  · have hfle : f u ≤ f v := hfmono.monotoneOn (Set.mem_Ioi.mpr hu) (Set.mem_Ioi.mpr hv) hge
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hfle) (sub_nonpos.mpr hge)

private lemma part1_2d {a b c : ℝ} {f : ℝ → ℝ} {x1s x2s : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hx1s : 0 < x1s) (hx2s : 0 < x2s)
    (hfcont : ContinuousOn f (Set.Ioi 0))
    (hfmono : StrictMonoOn f (Set.Ioi 0)) (hfpos : ∀ r > 0, 0 < f r)
    (heq1 : a - f x2s * x1s = 0) (heq2 : b * x1s - c * x2s = 0)
    (x1 x2 : ℝ → ℝ)
    (hsol : ∀ t ≥ 0, 0 < x1 t ∧ 0 < x2 t ∧
      HasDerivAt x1 (a - f (x2 t) * x1 t) t ∧
      HasDerivAt x2 (b * x1 t - c * x2 t) t) :
    Tendsto x1 atTop (𝓝 x1s) ∧ Tendsto x2 atTop (𝓝 x2s) := by
  let V : ℝ → ℝ := fun t =>
    b * (x1 t - x1s - x1s * Real.log (x1 t / x1s)) + ∫ s in x2s..(x2 t), (f s - f x2s)
  let h : ℝ → ℝ := fun t =>
    b * f x2s * (x1 t - x1s) ^ 2 / x1 t + c * (f (x2 t) - f x2s) * (x2 t - x2s)
  have hV0 : ∀ t ≥ 0, 0 ≤ V t := by
    intro t ht
    have hx1 := (hsol t ht).1
    have hx2 := (hsol t ht).2.1
    have h1 : 0 ≤ b * (x1 t - x1s - x1s * Real.log (x1 t / x1s)) := by
      have hrew : x1 t - x1s - x1s * Real.log (x1 t / x1s) =
          x1s * (x1 t / x1s - 1 - Real.log (x1 t / x1s)) := by
        field_simp [ne_of_gt hx1s]
      rw [hrew]
      exact mul_nonneg (le_of_lt hb)
        (mul_nonneg (le_of_lt hx1s) (log_lyap_nonneg (div_pos hx1 hx1s)))
    have h2 : 0 ≤ ∫ s in x2s..(x2 t), (f s - f x2s) :=
      integral_f_sub_nonneg hx2s hx2 hfmono
    exact add_nonneg h1 h2
  have hh0 : ∀ t ≥ 0, 0 ≤ h t := by
    intro t ht
    have hx1 := (hsol t ht).1
    have hx2 := (hsol t ht).2.1
    have h1 : 0 ≤ b * f x2s * (x1 t - x1s) ^ 2 / x1 t := by
      have := hfpos x2s hx2s
      positivity
    have h2 : 0 ≤ c * (f (x2 t) - f x2s) * (x2 t - x2s) := by
      rw [mul_assoc]
      exact mul_nonneg (le_of_lt hc) (mono_prod_nonneg hx2 hx2s hfmono)
    exact add_nonneg h1 h2
  have hVderiv : ∀ t ≥ 0, HasDerivAt V (-h t) t := by
    intro t ht
    obtain ⟨hx1, hx2, hx1d, hx2d⟩ := hsol t ht
    have hdiv : HasDerivAt (fun s => x1 s / x1s) ((a - f (x2 t) * x1 t) / x1s) t :=
      hx1d.div_const x1s
    have hlog : HasDerivAt (fun s => Real.log (x1 s / x1s))
        (((a - f (x2 t) * x1 t) / x1s) / (x1 t / x1s)) t :=
      hdiv.log (ne_of_gt (div_pos hx1 hx1s))
    have hpart1 : HasDerivAt (fun s => b * (x1 s - x1s - x1s * Real.log (x1 s / x1s)))
        (b * ((a - f (x2 t) * x1 t) - x1s * (((a - f (x2 t) * x1 t) / x1s) / (x1 t / x1s)))) t := by
      have hd1 : HasDerivAt (fun s => x1 s - x1s) (a - f (x2 t) * x1 t) t :=
        hx1d.sub_const x1s
      have hd2 : HasDerivAt (fun s => x1s * Real.log (x1 s / x1s))
          (x1s * (((a - f (x2 t) * x1 t) / x1s) / (x1 t / x1s))) t :=
        hlog.const_mul x1s
      exact (hd1.sub hd2).const_mul b
    have hFderiv : HasDerivAt (fun w => ∫ s in x2s..w, (f s - f x2s)) (f (x2 t) - f x2s) (x2 t) := by
      have hsub : Set.uIcc x2s (x2 t) ⊆ Set.Ioi 0 := by
        intro s hs
        rw [Set.mem_Ioi]
        have hmin : 0 < min x2s (x2 t) := lt_min hx2s hx2
        exact lt_of_lt_of_le hmin hs.1
      have hfc : ContinuousOn (fun s => f s - f x2s) (Set.Ioi 0) :=
        hfcont.sub continuousOn_const
      have hint : IntervalIntegrable (fun s => f s - f x2s) volume x2s (x2 t) :=
        (hfc.mono hsub).intervalIntegrable
      have hca : ContinuousAt (fun s => f s - f x2s) (x2 t) :=
        hfc.continuousAt (isOpen_Ioi.mem_nhds hx2)
      have hsm : StronglyMeasurableAtFilter (fun s => f s - f x2s) (𝓝 (x2 t)) volume :=
        hfc.stronglyMeasurableAtFilter isOpen_Ioi (x2 t) hx2
      exact intervalIntegral.integral_hasDerivAt_right hint hsm hca
    have hpart2 : HasDerivAt (fun s => ∫ r in x2s..(x2 s), (f r - f x2s))
        ((f (x2 t) - f x2s) * (b * x1 t - c * x2 t)) t :=
      hFderiv.comp t hx2d
    have hsum := hpart1.add hpart2
    have hval :
        b * ((a - f (x2 t) * x1 t) - x1s * (((a - f (x2 t) * x1 t) / x1s) / (x1 t / x1s))) +
          (f (x2 t) - f x2s) * (b * x1 t - c * x2 t) = -h t := by
      have ha : a = f x2s * x1s := by linarith
      dsimp [h]
      rw [ha]
      field_simp [ne_of_gt hx1, ne_of_gt hx1s]
      have hid :
          b * (f x2s * x1s - f (x2 t) * x1 t) * (x1 t - x1s) +
            x1 t * (f (x2 t) - f x2s) * (b * x1 t - c * x2 t) +
            (b * f x2s * (x1 t - x1s) ^ 2 + x1 t * (f (x2 t) - f x2s) * c * (x2 t - x2s)) =
          x1 t * (f (x2 t) - f x2s) * (b * x1s - c * x2s) := by ring
      rw [heq2, mul_zero] at hid
      linarith
    rwa [hval] at hsum
  have hanti : AntitoneOn V (Set.Ici 0) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos hVderiv (fun t ht => neg_nonpos.mpr (hh0 t ht))
  set C := V 0 / (b * x1s)
  set m1 := x1s * Real.exp (-(C + 1))
  set M1 := x1s * (2 * (C + 1))
  have hm1pos : 0 < m1 := by positivity
  have hx1_bounds : ∀ t ≥ 0, m1 ≤ x1 t ∧ x1 t ≤ M1 := by
    intro t ht
    have hVt : V t ≤ V 0 := hanti (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht ht
    have hx1 := (hsol t ht).1
    have hx2 := (hsol t ht).2.1
    have hint0 : 0 ≤ ∫ s in x2s..(x2 t), (f s - f x2s) :=
      integral_f_sub_nonneg hx2s hx2 hfmono
    have h1 : b * (x1 t - x1s - x1s * Real.log (x1 t / x1s)) ≤ V 0 := by
      dsimp [V] at hVt
      linarith
    have hrew : b * (x1 t - x1s - x1s * Real.log (x1 t / x1s)) =
        (b * x1s) * (x1 t / x1s - 1 - Real.log (x1 t / x1s)) := by
      field_simp [ne_of_gt hx1s]
    rw [hrew] at h1
    have hdiv : x1 t / x1s - 1 - Real.log (x1 t / x1s) ≤ C :=
      (le_div_iff₀' (mul_pos hb hx1s)).mpr h1
    obtain ⟨hlo, hhi⟩ := log_lyap_bounds (div_pos hx1 hx1s) hdiv
    have hlo' := (le_div_iff₀ hx1s).mp hlo
    have hhi' := (div_le_iff₀ hx1s).mp hhi
    exact ⟨by dsimp [m1]; linarith, by dsimp [M1]; linarith⟩
  set m2 := min (x2 0) (b * m1 / c)
  set M2 := max (x2 0) (b * M1 / c)
  have hm2pos : 0 < m2 := lt_min (hsol 0 le_rfl).2.1 (by positivity)
  have hx2_bounds : ∀ t ≥ 0, m2 ≤ x2 t ∧ x2 t ≤ M2 := by
    have hGplus : AntitoneOn (fun t => Real.exp (c * t) * (x2 t - M2)) (Set.Ici 0) := by
      refine antitoneOn_Ici_of_hasDerivAt_nonpos
        (V' := fun t => Real.exp (c * t) * (b * x1 t - c * M2)) ?_ ?_
      · intro t ht
        have hexp : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * t) * c) t := by
          have hd : HasDerivAt (fun s => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
          simpa [mul_comm] using hd.exp
        have hx2d : HasDerivAt (fun s => x2 s - M2) (b * x1 t - c * x2 t) t :=
          (hsol t ht).2.2.2.sub_const M2
        have hmul := hexp.mul hx2d
        have heq : Real.exp (c * t) * c * (x2 t - M2) + Real.exp (c * t) * (b * x1 t - c * x2 t) =
            Real.exp (c * t) * (b * x1 t - c * M2) := by ring
        rwa [heq] at hmul
      · intro t ht
        have hx1M : x1 t ≤ M1 := (hx1_bounds t ht).2
        have hM2 : b * M1 / c ≤ M2 := le_max_right _ _
        have hbc : b * M1 ≤ c * M2 := (div_le_iff₀' hc).mp hM2
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by nlinarith)
    have hGminus : MonotoneOn (fun t => Real.exp (c * t) * (x2 t - m2)) (Set.Ici 0) := by
      refine monotoneOn_Ici_of_hasDerivAt_nonneg
        (V' := fun t => Real.exp (c * t) * (b * x1 t - c * m2)) ?_ ?_
      · intro t ht
        have hexp : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * t) * c) t := by
          have hd : HasDerivAt (fun s => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
          simpa [mul_comm] using hd.exp
        have hx2d : HasDerivAt (fun s => x2 s - m2) (b * x1 t - c * x2 t) t :=
          (hsol t ht).2.2.2.sub_const m2
        have hmul := hexp.mul hx2d
        have heq : Real.exp (c * t) * c * (x2 t - m2) + Real.exp (c * t) * (b * x1 t - c * x2 t) =
            Real.exp (c * t) * (b * x1 t - c * m2) := by ring
        rwa [heq] at hmul
      · intro t ht
        have hx1m : m1 ≤ x1 t := (hx1_bounds t ht).1
        have hm2 : m2 ≤ b * m1 / c := min_le_right _ _
        have hbc : c * m2 ≤ b * m1 := (le_div_iff₀' hc).mp hm2
        exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by nlinarith)
    intro t ht
    constructor
    · have h0 := hGminus (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht ht
      simp only [mul_zero, Real.exp_zero, one_mul] at h0
      have hge0 : 0 ≤ x2 0 - m2 := sub_nonneg.mpr (min_le_left _ _)
      have hpos : 0 ≤ Real.exp (c * t) * (x2 t - m2) := le_trans hge0 h0
      have := nonneg_of_mul_nonneg_right hpos (Real.exp_pos _)
      linarith
    · have h0 := hGplus (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht ht
      simp only [mul_zero, Real.exp_zero, one_mul] at h0
      have hle0 : x2 0 - M2 ≤ 0 := sub_nonpos.mpr (le_max_left _ _)
      have hnonpos : Real.exp (c * t) * (x2 t - M2) ≤ 0 := le_trans h0 hle0
      have := nonpos_of_mul_nonpos_right hnonpos (Real.exp_pos _)
      linarith
  have hm1_le_M1 : m1 ≤ M1 := le_trans (hx1_bounds 0 le_rfl).1 (hx1_bounds 0 le_rfl).2
  have hm2_le_M2 : m2 ≤ M2 := le_trans (hx2_bounds 0 le_rfl).1 (hx2_bounds 0 le_rfl).2
  have hM1pos : 0 < M1 := lt_of_lt_of_le hm1pos hm1_le_M1
  have hM2pos : 0 < M2 := lt_of_lt_of_le hm2pos hm2_le_M2
  set K1 := |a| + f M2 * M1
  set K2 := b * M1 + c * M2
  have hK1 : 0 ≤ K1 := by
    have := hfpos M2 hM2pos
    positivity
  have hK2 : 0 ≤ K2 := by positivity
  have hlip1 : ∀ s ≥ 0, ∀ t ≥ 0, |x1 s - x1 t| ≤ K1 * |s - t| := by
    refine lipschitz_Ici_of_hasDerivAt_bound hK1 (fun t ht => (hsol t ht).2.2.1) ?_
    intro t ht
    obtain ⟨_, hx1hi⟩ := hx1_bounds t ht
    obtain ⟨_, hx2hi⟩ := hx2_bounds t ht
    have hfub : f (x2 t) ≤ f M2 :=
      hfmono.monotoneOn (Set.mem_Ioi.mpr (hsol t ht).2.1) (Set.mem_Ioi.mpr hM2pos) hx2hi
    have hfnn : 0 ≤ f (x2 t) := le_of_lt (hfpos _ (hsol t ht).2.1)
    have hx1nn : 0 ≤ x1 t := le_of_lt (hsol t ht).1
    have hprod : |f (x2 t) * x1 t| ≤ f M2 * M1 := by
      rw [abs_of_nonneg (mul_nonneg hfnn hx1nn)]
      exact mul_le_mul hfub hx1hi hx1nn (le_of_lt (hfpos M2 hM2pos))
    have hsub := abs_sub a (f (x2 t) * x1 t)
    dsimp [K1]
    linarith
  have hlip2 : ∀ s ≥ 0, ∀ t ≥ 0, |x2 s - x2 t| ≤ K2 * |s - t| := by
    refine lipschitz_Ici_of_hasDerivAt_bound hK2 (fun t ht => (hsol t ht).2.2.2) ?_
    intro t ht
    have hx1hi := (hx1_bounds t ht).2
    have hx2hi := (hx2_bounds t ht).2
    have hx1nn : 0 ≤ x1 t := le_of_lt (hsol t ht).1
    have hx2nn : 0 ≤ x2 t := le_of_lt (hsol t ht).2.1
    calc |b * x1 t - c * x2 t| ≤ |b * x1 t| + |c * x2 t| := abs_sub _ _
      _ = b * x1 t + c * x2 t := by
        rw [abs_of_nonneg (mul_nonneg (le_of_lt hb) hx1nn),
          abs_of_nonneg (mul_nonneg (le_of_lt hc) hx2nn)]
      _ ≤ b * M1 + c * M2 := by nlinarith
  let Φ : ℝ × ℝ → ℝ := fun p =>
    b * f x2s * (p.1 - x1s) ^ 2 / p.1 + c * (f p.2 - f x2s) * (p.2 - x2s)
  let B : Set (ℝ × ℝ) := Set.Icc m1 M1 ×ˢ Set.Icc m2 M2
  have hBcomp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hΦcont : ContinuousOn Φ B := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => b * f x2s * (p.1 - x1s) ^ 2 / p.1) B := by
      refine ContinuousOn.div ?_ continuousOn_fst ?_
      · fun_prop
      · intro p hp
        exact ne_of_gt (lt_of_lt_of_le hm1pos hp.1.1)
    have h2 : ContinuousOn (fun p : ℝ × ℝ => c * (f p.2 - f x2s) * (p.2 - x2s)) B := by
      have hf2 : ContinuousOn (fun p : ℝ × ℝ => f p.2) B :=
        hfcont.comp continuousOn_snd (fun p hp => lt_of_lt_of_le hm2pos hp.2.1)
      exact (continuousOn_const.mul (hf2.sub continuousOn_const)).mul
        (continuousOn_snd.sub continuousOn_const)
    exact h1.add h2
  have hΦuc : UniformContinuousOn Φ B := hBcomp.uniformContinuousOn_of_continuous hΦcont
  have huc : ∀ ε > 0, ∃ δ > 0, ∀ s ≥ 0, ∀ t ≥ 0, |s - t| ≤ δ → |h s - h t| ≤ ε := by
    rw [Metric.uniformContinuousOn_iff] at hΦuc
    intro ε hε
    obtain ⟨η, hηpos, hη⟩ := hΦuc ε hε
    set K := max (max K1 K2) 1
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨η / (2 * K), by positivity, fun s hs t ht hst => ?_⟩
    have hsB : (x1 s, x2 s) ∈ B := ⟨hx1_bounds s hs, hx2_bounds s hs⟩
    have htB : (x1 t, x2 t) ∈ B := ⟨hx1_bounds t ht, hx2_bounds t ht⟩
    have hdist : dist (x1 s, x2 s) (x1 t, x2 t) < η := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |x1 s - x1 t| ≤ K1 * |s - t| := hlip1 s hs t ht
      have h2 : |x2 s - x2 t| ≤ K2 * |s - t| := hlip2 s hs t ht
      have hK1K : K1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
      have hK2K : K2 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
      have h1' : |x1 s - x1 t| ≤ K * (η / (2 * K)) :=
        le_trans h1 (mul_le_mul hK1K hst (abs_nonneg _) (le_of_lt hKpos))
      have h2' : |x2 s - x2 t| ≤ K * (η / (2 * K)) :=
        le_trans h2 (mul_le_mul hK2K hst (abs_nonneg _) (le_of_lt hKpos))
      have hhalf : K * (η / (2 * K)) = η / 2 := by field_simp [ne_of_gt hKpos]
      rw [hhalf] at h1' h2'
      exact max_lt (by linarith) (by linarith)
    have hΦd := hη (x1 s, x2 s) hsB (x1 t, x2 t) htB hdist
    rw [Real.dist_eq] at hΦd
    exact le_of_lt hΦd
  have hhtend : Tendsto h atTop (𝓝 0) := barbalat hV0 hh0 hVderiv huc
  have hterm1 : Tendsto (fun t => b * f x2s * (x1 t - x1s) ^ 2 / x1 t) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hhtend
    · refine eventually_atTop.mpr ⟨0, fun t ht => ?_⟩
      have := (hsol t ht).1
      have := hfpos x2s hx2s
      positivity
    · refine eventually_atTop.mpr ⟨0, fun t ht => ?_⟩
      dsimp [h]
      have h2 : 0 ≤ c * (f (x2 t) - f x2s) * (x2 t - x2s) := by
        rw [mul_assoc]
        exact mul_nonneg (le_of_lt hc) (mono_prod_nonneg (hsol t ht).2.1 hx2s hfmono)
      linarith
  have hterm2 : Tendsto (fun t => c * (f (x2 t) - f x2s) * (x2 t - x2s)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hhtend
    · refine eventually_atTop.mpr ⟨0, fun t ht => ?_⟩
      rw [mul_assoc]
      exact mul_nonneg (le_of_lt hc) (mono_prod_nonneg (hsol t ht).2.1 hx2s hfmono)
    · refine eventually_atTop.mpr ⟨0, fun t ht => ?_⟩
      dsimp [h]
      have := (hsol t ht).1
      have := hfpos x2s hx2s
      have h1 : 0 ≤ b * f x2s * (x1 t - x1s) ^ 2 / x1 t := by positivity
      linarith
  constructor
  · rw [Metric.tendsto_atTop] at hterm1 ⊢
    intro ε hε
    have hcoeff : 0 < b * f x2s / M1 := div_pos (mul_pos hb (hfpos x2s hx2s)) hM1pos
    obtain ⟨N, hN⟩ := hterm1 ((b * f x2s / M1) * ε ^ 2) (by positivity)
    refine ⟨max N 0, fun t ht => ?_⟩
    have htN : N ≤ t := le_trans (le_max_left _ _) ht
    have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
    have hlt := hN t htN
    rw [Real.dist_eq, sub_zero] at hlt
    have hlt' : b * f x2s * (x1 t - x1s) ^ 2 / x1 t < (b * f x2s / M1) * ε ^ 2 :=
      lt_of_le_of_lt (le_abs_self _) hlt
    have hx1hi := (hx1_bounds t ht0).2
    have hx1pos := (hsol t ht0).1
    have hge : (b * f x2s / M1) * (x1 t - x1s) ^ 2 ≤ b * f x2s * (x1 t - x1s) ^ 2 / x1 t := by
      have hrw : (b * f x2s / M1) * (x1 t - x1s) ^ 2 = (b * f x2s * (x1 t - x1s) ^ 2) / M1 := by
        ring
      rw [hrw]
      exact div_le_div_of_nonneg_left (by have := hfpos x2s hx2s; positivity) hx1pos hx1hi
    have hsq : (x1 t - x1s) ^ 2 < ε ^ 2 :=
      lt_of_mul_lt_mul_left (lt_of_le_of_lt hge hlt') (le_of_lt hcoeff)
    rw [Real.dist_eq]
    nlinarith [sq_abs (x1 t - x1s), abs_nonneg (x1 t - x1s)]
  · have hprod : Tendsto (fun t => (f (x2 t) - f x2s) * (x2 t - x2s)) atTop (𝓝 0) := by
      have hdiv := hterm2.const_mul c⁻¹
      simp only [mul_zero] at hdiv
      refine hdiv.congr fun t => ?_
      field_simp [ne_of_gt hc]
    exact tendsto_of_strictMono_prod_tendsto_zero hx2s hfmono (fun t ht => (hsol t ht).2.1) hprod

private lemma part1_1d {a b c : ℝ} {f : ℝ → ℝ} {x1s x2s : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hx1s : 0 < x1s) (hx2s : 0 < x2s)
    (hfcont : ContinuousOn f (Set.Ioi 0))
    (hfmono : StrictMonoOn f (Set.Ioi 0)) (hfpos : ∀ r > 0, 0 < f r)
    (heq1 : a - f x2s * x1s = 0) (heq2 : b * x1s - c * x2s = 0)
    (u : ℝ → ℝ)
    (hsol : ∀ t ≥ 0, 0 < u t ∧ HasDerivAt u (a - f (b / c * u t) * u t) t) :
    Tendsto u atTop (𝓝 x1s) := by
  have hx2eq : b / c * x1s = x2s := by
    field_simp [ne_of_gt hc]
    linarith
  have hbc_pos : 0 < b / c := div_pos hb hc
  have hprod_nn : ∀ r > 0, 0 ≤ (f (b / c * r) - f x2s) * (r - x1s) := by
    intro r hr
    have h1 := mono_prod_nonneg (mul_pos hbc_pos hr) (mul_pos hbc_pos hx1s) hfmono
    rw [hx2eq] at h1
    have hrw : (f (b / c * r) - f x2s) * (b / c * r - x2s) =
        (b / c) * ((f (b / c * r) - f x2s) * (r - x1s)) := by
      rw [← hx2eq]
      ring
    rw [hrw] at h1
    exact nonneg_of_mul_nonneg_right h1 hbc_pos
  let V : ℝ → ℝ := fun t => u t - x1s - x1s * Real.log (u t / x1s)
  let h : ℝ → ℝ := fun t =>
    f x2s * (u t - x1s) ^ 2 / u t + (f (b / c * u t) - f x2s) * (u t - x1s)
  have hV0 : ∀ t ≥ 0, 0 ≤ V t := by
    intro t ht
    have hu := (hsol t ht).1
    have hrew : V t = x1s * (u t / x1s - 1 - Real.log (u t / x1s)) := by
      dsimp [V]
      field_simp [ne_of_gt hx1s]
    rw [hrew]
    exact mul_nonneg (le_of_lt hx1s) (log_lyap_nonneg (div_pos hu hx1s))
  have hh0 : ∀ t ≥ 0, 0 ≤ h t := by
    intro t ht
    have hu := (hsol t ht).1
    have h1 : 0 ≤ f x2s * (u t - x1s) ^ 2 / u t := by
      have := hfpos x2s hx2s
      positivity
    exact add_nonneg h1 (hprod_nn (u t) hu)
  have hVderiv : ∀ t ≥ 0, HasDerivAt V (-h t) t := by
    intro t ht
    obtain ⟨hu, hud⟩ := hsol t ht
    have hdiv : HasDerivAt (fun s => u s / x1s) ((a - f (b / c * u t) * u t) / x1s) t :=
      hud.div_const x1s
    have hlog : HasDerivAt (fun s => Real.log (u s / x1s))
        (((a - f (b / c * u t) * u t) / x1s) / (u t / x1s)) t :=
      hdiv.log (ne_of_gt (div_pos hu hx1s))
    have hd : HasDerivAt V
        ((a - f (b / c * u t) * u t) - x1s * (((a - f (b / c * u t) * u t) / x1s) / (u t / x1s))) t :=
      (hud.sub_const x1s).sub (hlog.const_mul x1s)
    have hval :
        (a - f (b / c * u t) * u t) - x1s * (((a - f (b / c * u t) * u t) / x1s) / (u t / x1s)) =
          -h t := by
      have ha : a = f x2s * x1s := by linarith
      rw [ha]
      dsimp [h]
      field_simp [ne_of_gt hu, ne_of_gt hx1s]
      ring
    rwa [hval] at hd
  have hanti : AntitoneOn V (Set.Ici 0) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos hVderiv (fun t ht => neg_nonpos.mpr (hh0 t ht))
  set C := V 0 / x1s
  set m1 := x1s * Real.exp (-(C + 1))
  set M1 := x1s * (2 * (C + 1))
  have hm1pos : 0 < m1 := by positivity
  have hu_bounds : ∀ t ≥ 0, m1 ≤ u t ∧ u t ≤ M1 := by
    intro t ht
    have hVt : V t ≤ V 0 := hanti (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht ht
    have hu := (hsol t ht).1
    have hrew : V t = x1s * (u t / x1s - 1 - Real.log (u t / x1s)) := by
      dsimp [V]
      field_simp [ne_of_gt hx1s]
    rw [hrew] at hVt
    have hdiv : u t / x1s - 1 - Real.log (u t / x1s) ≤ C := (le_div_iff₀' hx1s).mpr hVt
    obtain ⟨hlo, hhi⟩ := log_lyap_bounds (div_pos hu hx1s) hdiv
    have hlo' := (le_div_iff₀ hx1s).mp hlo
    have hhi' := (div_le_iff₀ hx1s).mp hhi
    exact ⟨by dsimp [m1]; linarith, by dsimp [M1]; linarith⟩
  have hm1_le_M1 : m1 ≤ M1 := le_trans (hu_bounds 0 le_rfl).1 (hu_bounds 0 le_rfl).2
  have hM1pos : 0 < M1 := lt_of_lt_of_le hm1pos hm1_le_M1
  set K := |a| + f (b / c * M1) * M1
  have hK : 0 ≤ K := by
    have := hfpos (b / c * M1) (mul_pos hbc_pos hM1pos)
    positivity
  have hlip : ∀ s ≥ 0, ∀ t ≥ 0, |u s - u t| ≤ K * |s - t| := by
    refine lipschitz_Ici_of_hasDerivAt_bound hK (fun t ht => (hsol t ht).2) ?_
    intro t ht
    have huhi := (hu_bounds t ht).2
    have hupos := (hsol t ht).1
    have hfub : f (b / c * u t) ≤ f (b / c * M1) :=
      hfmono.monotoneOn (Set.mem_Ioi.mpr (mul_pos hbc_pos hupos))
        (Set.mem_Ioi.mpr (mul_pos hbc_pos hM1pos))
        (mul_le_mul_of_nonneg_left huhi (le_of_lt hbc_pos))
    have hfnn : 0 ≤ f (b / c * u t) := le_of_lt (hfpos _ (mul_pos hbc_pos hupos))
    have hprod : |f (b / c * u t) * u t| ≤ f (b / c * M1) * M1 := by
      rw [abs_of_nonneg (mul_nonneg hfnn (le_of_lt hupos))]
      exact mul_le_mul hfub huhi (le_of_lt hupos) (le_of_lt (hfpos _ (mul_pos hbc_pos hM1pos)))
    have hsub := abs_sub a (f (b / c * u t) * u t)
    dsimp [K]
    linarith
  let Φ : ℝ → ℝ := fun r =>
    f x2s * (r - x1s) ^ 2 / r + (f (b / c * r) - f x2s) * (r - x1s)
  have hΦcont : ContinuousOn Φ (Set.Icc m1 M1) := by
    have h1 : ContinuousOn (fun r => f x2s * (r - x1s) ^ 2 / r) (Set.Icc m1 M1) := by
      refine ContinuousOn.div (by fun_prop) continuousOn_id ?_
      intro r hr
      exact ne_of_gt (lt_of_lt_of_le hm1pos hr.1)
    have h2 : ContinuousOn (fun r => (f (b / c * r) - f x2s) * (r - x1s)) (Set.Icc m1 M1) := by
      have hf2 : ContinuousOn (fun r => f (b / c * r)) (Set.Icc m1 M1) :=
        hfcont.comp (continuousOn_const.mul continuousOn_id)
          (fun r hr => mul_pos hbc_pos (lt_of_lt_of_le hm1pos hr.1))
      exact (hf2.sub continuousOn_const).mul (continuousOn_id.sub continuousOn_const)
    exact h1.add h2
  have hΦuc : UniformContinuousOn Φ (Set.Icc m1 M1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hΦcont
  have huc : ∀ ε > 0, ∃ δ > 0, ∀ s ≥ 0, ∀ t ≥ 0, |s - t| ≤ δ → |h s - h t| ≤ ε := by
    rw [Metric.uniformContinuousOn_iff] at hΦuc
    intro ε hε
    obtain ⟨η, hηpos, hη⟩ := hΦuc ε hε
    set K' := max K 1
    have hK'pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨η / (2 * K'), by positivity, fun s hs t ht hst => ?_⟩
    have hdist : dist (u s) (u t) < η := by
      rw [Real.dist_eq]
      have h1 : |u s - u t| ≤ K' * (η / (2 * K')) :=
        le_trans (hlip s hs t ht)
          (mul_le_mul (le_max_left _ _) hst (abs_nonneg _) (le_of_lt hK'pos))
      have hhalf : K' * (η / (2 * K')) = η / 2 := by field_simp [ne_of_gt hK'pos]
      linarith
    have hΦd := hη (u s) (hu_bounds s hs) (u t) (hu_bounds t ht) hdist
    rw [Real.dist_eq] at hΦd
    exact le_of_lt hΦd
  have hhtend : Tendsto h atTop (𝓝 0) := barbalat hV0 hh0 hVderiv huc
  rw [Metric.tendsto_atTop] at hhtend ⊢
  intro ε hε
  have hcoeff : 0 < f x2s / M1 := div_pos (hfpos x2s hx2s) hM1pos
  obtain ⟨N, hN⟩ := hhtend ((f x2s / M1) * ε ^ 2) (by positivity)
  refine ⟨max N 0, fun t ht => ?_⟩
  have htN : N ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have hlt := hN t htN
  rw [Real.dist_eq, sub_zero] at hlt
  have hlt' : h t < (f x2s / M1) * ε ^ 2 := lt_of_le_of_lt (le_abs_self _) hlt
  have hu := (hsol t ht0).1
  have huhi := (hu_bounds t ht0).2
  have h2nn : 0 ≤ (f (b / c * u t) - f x2s) * (u t - x1s) := hprod_nn (u t) hu
  have hge : (f x2s / M1) * (u t - x1s) ^ 2 ≤ h t := by
    dsimp [h]
    have h1 : (f x2s / M1) * (u t - x1s) ^ 2 ≤ f x2s * (u t - x1s) ^ 2 / u t := by
      have hrw : (f x2s / M1) * (u t - x1s) ^ 2 = (f x2s * (u t - x1s) ^ 2) / M1 := by ring
      rw [hrw]
      exact div_le_div_of_nonneg_left (by have := hfpos x2s hx2s; positivity) hu huhi
    linarith
  have hsq : (u t - x1s) ^ 2 < ε ^ 2 :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt hge hlt') (le_of_lt hcoeff)
  rw [Real.dist_eq]
  nlinarith [sq_abs (u t - x1s), abs_nonneg (u t - x1s)]

private lemma part2_3d :
    ∃ (a : ℝ) (f g : ℝ → ℝ) (P Q : ℝ → ℝ → ℝ → ℝ) (x y z u : ℝ → ℝ) (L : ℝ),
      0 < a ∧
      ContinuousOn f (Set.Ioi 0) ∧ StrictMonoOn f (Set.Ioi 0) ∧
      (∀ r > 0, 0 < f r ∧ 0 < g r ∧ 0 < deriv g r) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ => P p.1 p.2.1 p.2.2)
        {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2} ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ => Q p.1 p.2.1 p.2.2)
        {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2} ∧
      (∀ r > 0, (a - g r * r = 0 ↔
        ∃ y0 > 0, ∃ z0 > 0, a - f y0 * r = 0 ∧ P r y0 z0 = 0 ∧ Q r y0 z0 = 0)) ∧
      x 0 = u 0 ∧
      (∀ t ≥ 0, 0 < x t ∧ 0 < y t ∧ 0 < z t ∧ 0 < u t ∧
        HasDerivAt x (a - f (y t) * x t) t ∧
        HasDerivAt y (P (x t) (y t) (z t)) t ∧
        HasDerivAt z (Q (x t) (y t) (z t)) t ∧
        HasDerivAt u (a - g (u t) * u t) t) ∧
      Tendsto u atTop (𝓝 L) ∧ ¬ Tendsto x atTop (𝓝 L) := by
  let a : ℝ := 4
  let f : ℝ → ℝ := id
  let g : ℝ → ℝ := id
  let P : ℝ → ℝ → ℝ → ℝ := fun x0 y0 _ => (x0 - 2 - y0 * (4 - y0 * x0)) / x0
  let Q : ℝ → ℝ → ℝ → ℝ := fun x0 _ _ => 2 - x0
  let x : ℝ → ℝ := fun t => 2 + Real.sin t / 2
  let z : ℝ → ℝ := fun t => 2 + Real.cos t / 2
  let y : ℝ → ℝ := fun t => (6 - z t) / x t
  let u : ℝ → ℝ := fun _ => 2
  refine ⟨a, f, g, P, Q, x, y, z, u, 2, by norm_num, continuousOn_id,
    fun _ _ _ _ h => h, ?_, ?_, ?_, ?_, ?_, ?_, tendsto_const_nhds, ?_⟩
  · intro r hr
    refine ⟨hr, hr, ?_⟩
    rw [(hasDerivAt_id r).deriv]
    norm_num
  · refine ContinuousOn.div ?_ continuousOn_fst (fun p hp => ne_of_gt hp.1)
    fun_prop
  · fun_prop
  · intro r hr
    constructor
    · intro hEq
      dsimp [a, g] at hEq
      have hr2 : r = 2 := by nlinarith
      refine ⟨2, by norm_num, 2, by norm_num, ?_, ?_, ?_⟩
      · dsimp [a, f]; linarith
      · dsimp [P]; rw [hr2]; norm_num
      · dsimp [Q]; linarith
    · rintro ⟨y0, _, z0, _, _, _, hQ⟩
      dsimp [Q] at hQ
      have hr2 : r = 2 := by linarith
      dsimp [a, g]
      rw [hr2]
      norm_num
  · dsimp [x, u]
    simp
  · intro t _
    have hs1 : -1 ≤ Real.sin t := Real.neg_one_le_sin t
    have hs2 : Real.sin t ≤ 1 := Real.sin_le_one t
    have hc1 : -1 ≤ Real.cos t := Real.neg_one_le_cos t
    have hc2 : Real.cos t ≤ 1 := Real.cos_le_one t
    have hxpos : 0 < x t := by dsimp [x]; linarith
    have hzpos : 0 < z t := by dsimp [z]; linarith
    have hypos : 0 < y t := by
      dsimp [y, z]
      exact div_pos (by linarith) hxpos
    have hxd : HasDerivAt x (Real.cos t / 2) t := by
      have h1 := (Real.hasDerivAt_sin t).div_const 2
      simpa [x] using h1.const_add 2
    have hzd : HasDerivAt z (-(Real.sin t) / 2) t := by
      have h1 := (Real.hasDerivAt_cos t).div_const 2
      simpa [z] using h1.const_add 2
    have hxd' : HasDerivAt x (a - f (y t) * x t) t := by
      have heq : Real.cos t / 2 = a - f (y t) * x t := by
        dsimp [a, f, y, z]
        field_simp [ne_of_gt hxpos]
        ring
      rwa [heq] at hxd
    have hzd' : HasDerivAt z (Q (x t) (y t) (z t)) t := by
      have heq : -(Real.sin t) / 2 = Q (x t) (y t) (z t) := by
        dsimp [Q, x]
        ring
      rwa [heq] at hzd
    have hyd' : HasDerivAt y (P (x t) (y t) (z t)) t := by
      have hnum : HasDerivAt (fun s => 6 - z s) (-(-(Real.sin t) / 2)) t :=
        hzd.const_sub 6
      have hquot := hnum.div hxd (ne_of_gt hxpos)
      have hyx : y t * x t = 6 - z t := div_mul_cancel₀ (6 - z t) (ne_of_gt hxpos)
      have h4yx : 4 - y t * x t = Real.cos t / 2 := by
        rw [hyx]
        dsimp [z]
        ring
      have hx2 : x t - 2 = Real.sin t / 2 := by
        dsimp [x]
        ring
      have heq : (-(-(Real.sin t) / 2) * x t - (6 - z t) * (Real.cos t / 2)) / x t ^ 2 =
          P (x t) (y t) (z t) := by
        dsimp [P]
        rw [h4yx, hx2]
        dsimp [y]
        field_simp [ne_of_gt hxpos]
      rwa [heq] at hquot
    have hud' : HasDerivAt u (a - g (u t) * u t) t := by
      have hc : HasDerivAt u 0 t := hasDerivAt_const t (2 : ℝ)
      have heq : (0 : ℝ) = a - g (u t) * u t := by
        dsimp [a, g, u]
        norm_num
      rwa [heq] at hc
    exact ⟨hxpos, hypos, hzpos, by norm_num, hxd', hyd', hzd', hud'⟩
  · intro htend
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (1 / 4) (by norm_num)
    obtain ⟨k, hk⟩ := exists_nat_gt (N / (2 * Real.pi))
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hk' : N < (k : ℝ) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hk
    set t := Real.pi / 2 + (k : ℝ) * (2 * Real.pi)
    have htN : N ≤ t := by
      dsimp [t]
      linarith [Real.pi_pos]
    have hdist := hN t htN
    rw [Real.dist_eq] at hdist
    have hsin : Real.sin t = 1 := by
      dsimp [t]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hval : |x t - 2| = 1 / 2 := by
      dsimp [x]
      rw [hsin]
      norm_num
    linarith

end OMA.P_mo_330432

theorem OMA.solution : type_of% @OMA.S_mo_330432.main := by
  refine ⟨?_, OMA.P_mo_330432.part2_3d⟩
  intro a b c f x1s x2s _ hb hc hx1s hx2s hfcont hfmono hfpos heq1 heq2
  exact ⟨OMA.P_mo_330432.part1_unique hb hc hx1s hx2s hfmono hfpos heq1 heq2,
    OMA.P_mo_330432.part1_2d hb hc hx1s hx2s hfcont hfmono hfpos heq1 heq2,
    OMA.P_mo_330432.part1_1d hb hc hx1s hx2s hfcont hfmono hfpos heq1 heq2⟩
