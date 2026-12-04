import OMAStatements.S_arxiv_2502_16673

open Filter Topology

-- Credit: @dr-jun
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16673.main := by
  intro ψ γ hcont htend hmono ζ
  have h1 : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ψ (γ (ζ - 1)) η < ζ :=
    (htend (ζ - 1)).eventually (Iio_mem_nhds (by linarith))
  have h2 : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ζ < ψ (γ (ζ + 1)) η :=
    (htend (ζ + 1)).eventually (Ioi_mem_nhds (by linarith))
  have h12 : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ψ (γ (ζ - 1)) η < ζ ∧ ζ < ψ (γ (ζ + 1)) η :=
    h1.and h2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h12
  obtain ⟨δ, hδ, hδ_prop⟩ := h12
  let ηs : ℕ → ℝ := fun t => δ / ((t : ℝ) + 2)
  have hη_pos : ∀ t, 0 < ηs t := fun t => div_pos hδ (by positivity)
  have hη_ne : ∀ t, ηs t ≠ 0 := fun t => (hη_pos t).ne'
  have hη_lt : ∀ t, dist (ηs t) 0 < δ := by
    intro t
    rw [Real.dist_eq, sub_zero, abs_of_pos (hη_pos t)]
    exact div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) t])
  have hab : γ (ζ - 1) ≤ γ (ζ + 1) := hmono (by linarith)
  have hex : ∀ t, ∃ g ∈ Set.Icc (γ (ζ - 1)) (γ (ζ + 1)), ψ g (ηs t) = ζ := by
    intro t
    have hbounds := hδ_prop (hη_lt t) (hη_ne t)
    have hct : ContinuousOn (fun g => ψ g (ηs t)) (Set.Icc (γ (ζ - 1)) (γ (ζ + 1))) := by
      have hmap : ContinuousOn (fun g : ℝ => (g, ηs t)) (Set.Icc (γ (ζ - 1)) (γ (ζ + 1))) :=
        continuousOn_id.prodMk continuousOn_const
      refine hcont.comp hmap ?_
      intro g _
      exact ⟨Set.mem_univ g, hη_ne t⟩
    exact intermediate_value_Icc hab hct ⟨hbounds.1.le, hbounds.2.le⟩
  refine ⟨fun t => (hex t).choose, ηs, ?_, hη_ne, ?_, fun t => (hex t).choose_spec.2⟩
  · refine ⟨max |γ (ζ - 1)| |γ (ζ + 1)|, fun t => ?_⟩
    have hm := (hex t).choose_spec.1
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (γ (ζ - 1)), le_max_left |γ (ζ - 1)| |γ (ζ + 1)|, hm.1]
    · linarith [le_abs_self (γ (ζ + 1)), le_max_right |γ (ζ - 1)| |γ (ζ + 1)|, hm.2]
  · have hinv : Tendsto (fun t : ℕ => ((t : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ηs, div_eq_mul_inv] using hinv.const_mul δ
