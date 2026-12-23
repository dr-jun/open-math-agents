import OMAStatements.S_mo_454050

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_454050.main := by
  intro Ω H mΩ _ _ _ _ f S hS_norm hS_cont F hF_meas u hu_prog hu_int
  have hS_joint : Continuous (fun p : NNReal × H => S (p.1 : ℝ) p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨r₀, x₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont0 : ContinuousAt (fun r : NNReal => S (r : ℝ) x₀) r₀ :=
      ((hS_cont x₀).comp NNReal.continuous_coe).continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hcont0 (ε / 2) (half_pos hε)
    refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), ?_⟩
    rintro ⟨r, x⟩ hdist
    have hr : dist r r₀ < δ₁ := (le_max_left _ _).trans_lt (lt_of_lt_of_le hdist (min_le_left _ _))
    have hx : dist x x₀ < ε / 2 := (le_max_right _ _).trans_lt (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [dist_eq_norm] at hx ⊢
    have h1 : ‖S (r : ℝ) (x - x₀)‖ ≤ ‖x - x₀‖ :=
      calc ‖S (r : ℝ) (x - x₀)‖
          ≤ ‖S (r : ℝ)‖ * ‖x - x₀‖ := (S (r : ℝ)).le_opNorm (x - x₀)
        _ ≤ 1 * ‖x - x₀‖ := mul_le_mul_of_nonneg_right (hS_norm (r : ℝ) r.coe_nonneg) (norm_nonneg _)
        _ = ‖x - x₀‖ := one_mul _
    have h2 : ‖S (r : ℝ) x₀ - S (r₀ : ℝ) x₀‖ < ε / 2 := by
      simpa [dist_eq_norm] using hδ₁_spec hr
    calc ‖S (r : ℝ) x - S (r₀ : ℝ) x₀‖
        = ‖S (r : ℝ) (x - x₀) + (S (r : ℝ) x₀ - S (r₀ : ℝ) x₀)‖ := by
          rw [map_sub]; abel_nf
      _ ≤ ‖S (r : ℝ) (x - x₀)‖ + ‖S (r : ℝ) x₀ - S (r₀ : ℝ) x₀‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (h1.trans_lt hx) h2
      _ = ε := add_halves ε
  have hjoint_meas : ∀ t : NNReal,
      StronglyMeasurable[(inferInstance : MeasurableSpace ℝ).prod (f t)] (fun p : ℝ × Ω =>
        S ((t : ℝ) - p.1).toNNReal (F p.1.toNNReal (u (min p.1.toNNReal t) p.2))) := by
    intro t
    let : MeasurableSpace Ω := f t
    have hm_idx : Measurable (fun p : ℝ × Ω =>
        ((⟨min p.1.toNNReal t, Set.mem_Iic.mpr (min_le_right _ _)⟩ : Set.Iic t), p.2)) :=
      ((continuous_real_toNNReal.min continuous_const).measurable.comp measurable_fst).subtype_mk.prodMk
        measurable_snd
    have hm_u : StronglyMeasurable (fun p : ℝ × Ω => u (min p.1.toNNReal t) p.2) :=
      (hu_prog t).comp_measurable hm_idx
    have hm_s : StronglyMeasurable (fun p : ℝ × Ω => p.1.toNNReal) :=
      (continuous_real_toNNReal.measurable.comp measurable_fst).stronglyMeasurable
    have hm_F : StronglyMeasurable (fun p : ℝ × Ω => F p.1.toNNReal (u (min p.1.toNNReal t) p.2)) :=
      hF_meas.comp_stronglyMeasurable (hm_s.prodMk hm_u)
    have hm_r : StronglyMeasurable (fun p : ℝ × Ω => ((t : ℝ) - p.1).toNNReal) :=
      (((continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).measurable).comp
        measurable_fst).stronglyMeasurable
    exact hS_joint.comp_stronglyMeasurable (hm_r.prodMk hm_F)
  have h_adapted : StronglyAdapted f (fun (t : NNReal) (ω : Ω) =>
      ∫ s in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - s) (F s.toNNReal (u s.toNNReal ω))) := by
    intro t
    dsimp only
    have heq : (fun ω : Ω =>
          ∫ s in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - s) (F s.toNNReal (u s.toNNReal ω))) =
        (fun ω : Ω =>
          ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
            S ((t : ℝ) - s).toNNReal (F s.toNNReal (u (min s.toNNReal t) ω))) := by
      ext ω
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
      have hst : s ≤ (t : ℝ) := hs.2
      have hsub : (((t : ℝ) - s).toNNReal : ℝ) = (t : ℝ) - s :=
        Real.coe_toNNReal _ (sub_nonneg.mpr hst)
      have hmin : min s.toNNReal t = s.toNNReal :=
        min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hst)
      rw [hsub, hmin]
    rw [heq]
    let : MeasurableSpace Ω := f t
    exact (hjoint_meas t).integral_prod_left (μ := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))
  refine h_adapted.isStronglyProgressive_of_continuous (fun ω => ?_)
  rw [continuous_iff_continuousAt]
  intro t₀
  let T : ℝ := (t₀ : ℝ) + 1
  have hT_nonneg : 0 ≤ T := by positivity
  let X : ℝ → H := fun s => F s.toNNReal (u s.toNNReal ω)
  let G : NNReal → ℝ → H := fun t s =>
    (Set.Ioc (0 : ℝ) (t : ℝ)).indicator (fun s => S ((t : ℝ) - s) (X s)) s
  have h_eq_nhd : ∀ᶠ (t : NNReal) in 𝓝 t₀,
      (∫ s in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - s) (X s)) =
        ∫ s in Set.Ioc (0 : ℝ) T, G t s := by
    have hmem : Set.Iio (t₀ + 1) ∈ 𝓝 t₀ :=
      isOpen_Iio.mem_nhds (lt_add_of_pos_right t₀ zero_lt_one)
    filter_upwards [hmem] with t ht
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    have hsub : Set.Ioc (0 : ℝ) (t : ℝ) ⊆ Set.Ioc (0 : ℝ) T :=
      Set.Ioc_subset_Ioc_right (by exact_mod_cast le_of_lt ht)
    symm
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  have h_slice_meas : ∀ t : NNReal,
      AEStronglyMeasurable (G t) (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
    intro t
    have hm_core : StronglyMeasurable (fun s : ℝ =>
        S ((t : ℝ) - s).toNNReal (F s.toNNReal (u (min s.toNNReal t) ω))) :=
      (hjoint_meas t).comp_measurable (measurable_id.prodMk measurable_const)
    have h_ind : G t = (Set.Ioc (0 : ℝ) (t : ℝ)).indicator (fun s =>
        S ((t : ℝ) - s).toNNReal (F s.toNNReal (u (min s.toNNReal t) ω))) := by
      ext s
      by_cases hs : s ∈ Set.Ioc (0 : ℝ) (t : ℝ)
      · have hst : s ≤ (t : ℝ) := hs.2
        simp [G, X, hs, max_eq_left (sub_nonneg.mpr hst),
          min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hst)]
      · simp [G, hs]
    rw [h_ind]
    exact (hm_core.indicator measurableSet_Ioc).aestronglyMeasurable
  have h_bound : ∀ t : NNReal, ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) T), ‖G t s‖ ≤ ‖X s‖ := by
    intro t
    refine ae_of_all _ (fun s => ?_)
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) (t : ℝ)
    · simp only [G, Set.indicator_of_mem hs]
      calc ‖S ((t : ℝ) - s) (X s)‖
          ≤ ‖S ((t : ℝ) - s)‖ * ‖X s‖ := (S _).le_opNorm _
        _ ≤ 1 * ‖X s‖ := mul_le_mul_of_nonneg_right (hS_norm _ (sub_nonneg.mpr hs.2)) (norm_nonneg _)
        _ = ‖X s‖ := one_mul _
    · simp [G, hs]
  have h_lim : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) T),
      Tendsto (fun t : NNReal => G t s) (𝓝 t₀) (𝓝 (G t₀ s)) := by
    have hne : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) T), s ≠ (t₀ : ℝ) :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with s hs hsne
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · have hmem : Set.Ioi (s.toNNReal) ∈ 𝓝 t₀ :=
        isOpen_Ioi.mem_nhds ((Real.toNNReal_lt_iff_lt_coe hs.1.le).mpr hlt)
      have hev : ∀ᶠ t in 𝓝 t₀, G t s = S ((t : ℝ) - s) (X s) := by
        filter_upwards [hmem] with t ht
        have hst : s < (t : ℝ) := (Real.toNNReal_lt_iff_lt_coe hs.1.le).mp ht
        simp [G, hs.1, hst.le]
      have h0 : G t₀ s = S ((t₀ : ℝ) - s) (X s) := by simp [G, hs.1, hlt.le]
      rw [h0]
      exact Tendsto.congr' (hev.mono fun _ h => h.symm)
        (((hS_cont (X s)).comp (NNReal.continuous_coe.sub continuous_const)).continuousAt)
    · have hmem : Set.Iio (s.toNNReal) ∈ 𝓝 t₀ :=
        isOpen_Iio.mem_nhds (Real.lt_toNNReal_iff_coe_lt.mpr hgt)
      have hev : ∀ᶠ t in 𝓝 t₀, G t s = 0 := by
        filter_upwards [hmem] with t ht
        have hts : (t : ℝ) < s := Real.lt_toNNReal_iff_coe_lt.mp ht
        have hnot : s ∉ Set.Ioc (0 : ℝ) (t : ℝ) := fun h => not_lt_of_ge h.2 hts
        simp [G, hnot]
      have h0 : G t₀ s = 0 := by
        have hnot : s ∉ Set.Ioc (0 : ℝ) (t₀ : ℝ) := fun h => not_lt_of_ge h.2 hgt
        simp [G, hnot]
      rw [h0]
      exact Tendsto.congr' (hev.mono fun _ h => h.symm) tendsto_const_nhds
  have htend := tendsto_integral_filter_of_dominated_convergence (fun s => ‖X s‖)
    (Eventually.of_forall h_slice_meas) (Eventually.of_forall h_bound)
    (hu_int ω T hT_nonneg) h_lim
  have heq0 : (∫ s in (0 : ℝ)..(t₀ : ℝ), S ((t₀ : ℝ) - s) (X s)) =
      ∫ s in Set.Ioc (0 : ℝ) T, G t₀ s := by
    rw [intervalIntegral.integral_of_le t₀.coe_nonneg]
    have hsub : Set.Ioc (0 : ℝ) (t₀ : ℝ) ⊆ Set.Ioc (0 : ℝ) T :=
      Set.Ioc_subset_Ioc_right (by linarith)
    symm
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  show Tendsto (fun t : NNReal => ∫ s in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - s) (X s)) (𝓝 t₀)
    (𝓝 (∫ s in (0 : ℝ)..(t₀ : ℝ), S ((t₀ : ℝ) - s) (X s)))
  rw [heq0]
  exact htend.congr' (h_eq_nhd.mono fun _ h => h.symm)
