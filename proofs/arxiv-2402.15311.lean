import OMAStatements.S_arxiv_2402_15311

open Filter Set
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0
  have : Fintype V := Fintype.ofFinite V
  let w : ℝ → V → ℝ := fun t i => v t i - u t i
  let dw : ℝ → V → ℝ := fun t i => dv t i - du t i
  have hw_deriv : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      HasDerivWithinAt (fun s : ℝ => w s i) (dw t i) (Ici 0) t := by
    intro t ht i
    exact (hv t ht i).sub (hu t ht i)
  have hw_ineq : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      dw t i < ∑ j ∈ N i, a t i j * (w t j - w t i) := by
    intro t ht i
    have hi := hineq t ht i
    have hsum :
        ∑ j ∈ N i, a t i j * (v t j - v t i) - ∑ j ∈ N i, a t i j * (u t j - u t i) =
        ∑ j ∈ N i, a t i j * (w t j - w t i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w]
      ring
    dsimp only [dw]
    linarith
  intro T hT i₀
  by_contra hnot
  have hTi₀ : 0 < w T i₀ := by
    dsimp only [w]
    linarith
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) T | ∀ i : V, w s i ≤ 0}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT⟩, fun i => by dsimp only [w]; linarith [h0 i]⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := ⟨T, fun s hs => hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_nonneg : 0 ≤ t₀ := le_csSup hS_bdd h0S
  have ht₀_le_T : t₀ ≤ T := csSup_le hS_ne (fun s hs => hs.1.2)
  have ht₀_w : ∀ i : V, w t₀ i ≤ 0 := by
    intro i
    by_contra hi
    have hi : 0 < w t₀ i := lt_of_not_ge hi
    have hcont : ContinuousWithinAt (fun s : ℝ => w s i) (Ici 0) t₀ :=
      (hw_deriv t₀ ht₀_nonneg i).continuousWithinAt
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont (w t₀ i) hi
    have ht₀_pos : 0 < t₀ := by
      by_contra hle
      have hzero : t₀ = 0 := le_antisymm (not_lt.mp hle) ht₀_nonneg
      rw [hzero] at hi
      linarith [h0S.2 i]
    have hlt : t₀ - δ < t₀ := by linarith
    obtain ⟨s, hsS, hst⟩ := exists_lt_of_lt_csSup hS_ne hlt
    have hs_le : s ≤ t₀ := le_csSup hS_bdd hsS
    have hdist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_le)]
      linarith
    have hwdist := hδ hsS.1.1 hdist
    rw [Real.dist_eq] at hwdist
    have hws_pos : 0 < w s i := by
      have := (abs_lt.mp hwdist).1
      linarith
    linarith [hsS.2 i]
  have ht₀_lt_T : t₀ < T := lt_of_le_of_ne ht₀_le_T (fun heq => by
    have := ht₀_w i₀
    rw [heq] at this
    linarith)
  have hstep : ∀ i : V, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, t₀ < s → s < t₀ + δ → w s i ≤ 0 := by
    intro i
    rcases lt_or_eq_of_le (ht₀_w i) with hlt | heq
    · have hcont : ContinuousWithinAt (fun s : ℝ => w s i) (Ici 0) t₀ :=
        (hw_deriv t₀ ht₀_nonneg i).continuousWithinAt
      rw [Metric.continuousWithinAt_iff] at hcont
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont (-w t₀ i) (by linarith)
      refine ⟨δ, hδ_pos, fun s hs1 hs2 => ?_⟩
      have hs0 : s ∈ Ici (0 : ℝ) := by
        show 0 ≤ s
        linarith
      have hdist : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs1)]
        linarith
      have hwdist := hδ hs0 hdist
      rw [Real.dist_eq] at hwdist
      have := (abs_lt.mp hwdist).2
      linarith
    · have hsum_nonpos : ∑ j ∈ N i, a t₀ i j * (w t₀ j - w t₀ i) ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => ?_
        have haj : 0 ≤ a t₀ i j := ha t₀ ht₀_nonneg i j hj
        have hwj : w t₀ j - w t₀ i ≤ 0 := by
          rw [heq, sub_zero]
          exact ht₀_w j
        exact mul_nonpos_of_nonneg_of_nonpos haj hwj
      have hdw_neg : dw t₀ i < 0 := lt_of_lt_of_le (hw_ineq t₀ ht₀_nonneg i) hsum_nonpos
      have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp (hw_deriv t₀ ht₀_nonneg i))
      rw [Metric.tendsto_nhdsWithin_nhds] at hslope
      obtain ⟨δ, hδ_pos, hδ⟩ := hslope (-dw t₀ i) (by linarith)
      refine ⟨δ, hδ_pos, fun s hs1 hs2 => ?_⟩
      have hs_mem : s ∈ Ici (0 : ℝ) \ {t₀} := ⟨by show 0 ≤ s; linarith, ne_of_gt hs1⟩
      have hdist : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs1)]
        linarith
      have hsl := hδ hs_mem hdist
      rw [Real.dist_eq] at hsl
      have hsl_neg : slope (fun r => w r i) t₀ s < 0 := by
        have := (abs_lt.mp hsl).2
        linarith
      rw [slope_def_field, heq, sub_zero] at hsl_neg
      have hpos : 0 < s - t₀ := sub_pos.mpr hs1
      have hw_neg : w s i < 0 := by
        by_contra hge
        have hge : 0 ≤ w s i := le_of_not_gt hge
        have : 0 ≤ w s i / (s - t₀) := div_nonneg hge hpos.le
        linarith
      exact hw_neg.le
  choose δ hδ_pos hδ_le using hstep
  have huniv_ne : (Finset.univ : Finset V).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let δmin : ℝ := min (T - t₀) ((Finset.univ : Finset V).inf' huniv_ne δ)
  have hδmin_pos : 0 < δmin := by
    refine lt_min (sub_pos.mpr ht₀_lt_T) ?_
    rw [Finset.lt_inf'_iff]
    exact fun i _ => hδ_pos i
  let s : ℝ := t₀ + δmin / 2
  have hs_gt : t₀ < s := by dsimp only [s]; linarith
  have hs_le_T : s ≤ T := by
    have h1 : δmin ≤ T - t₀ := min_le_left _ _
    dsimp only [s]
    linarith
  have hs_in_S : s ∈ S := by
    refine ⟨⟨by linarith, hs_le_T⟩, fun i => ?_⟩
    have hle_i : δmin ≤ δ i :=
      le_trans (min_le_right _ _) (Finset.inf'_le δ (Finset.mem_univ i))
    exact hδ_le i s hs_gt (by dsimp only [s]; linarith)
  have hs_le_t₀ : s ≤ t₀ := le_csSup hS_bdd hs_in_S
  linarith
