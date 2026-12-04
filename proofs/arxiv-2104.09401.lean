import OMAStatements.S_arxiv_2104_09401

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_09401.main := by
  intro κ F G _ _ a b
  funext i
  let μ := F i
  let ν := G i
  let α := a i
  let β := b i
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | α < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ β}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {z : ℝ × ℝ | α < z.1} :=
      measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
      measurableSet_lt measurable_fst measurable_snd
    have h3 : MeasurableSet {z : ℝ × ℝ | z.2 ≤ β} :=
      measurableSet_le measurable_snd measurable_const
    exact h1.inter (h2.inter h3)
  have hslice : ∀ x : ℝ, Prod.mk x ⁻¹' S = if x ∈ Ioc α β then Ioc x β else ∅ := by
    intro x
    split_ifs with hx
    · ext y
      simp only [mem_preimage, S, mem_ofPred_eq, mem_Ioc]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hx.1, h.1, h.2⟩⟩
    · ext y
      simp only [mem_preimage, S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      exact hx ⟨h.1, le_trans h.2.1.le h.2.2⟩
  have hprod : (μ.prod ν) S = ∫⁻ x in Ioc α β, ν (Ioc x β) ∂μ := by
    rw [Measure.prod_apply hS]
    have hfn : (fun x : ℝ => ν (Prod.mk x ⁻¹' S)) =
        (Ioc α β).indicator (fun x : ℝ => ν (Ioc x β)) := by
      funext x
      rw [hslice x]
      by_cases hx : x ∈ Ioc α β
      · simp [hx]
      · simp [hx]
    rw [hfn, lintegral_indicator measurableSet_Ioc]
  have hdiff : ∀ x ∈ Ioc α β, ν.real (Iic β) - ν.real (Iic x) = (ν (Ioc x β)).toReal := by
    intro x hx
    have hsub : Iic x ⊆ Iic β := Iic_subset_Iic.mpr hx.2
    have hset : Iic β \ Iic x = Ioc x β := by
      ext y
      simp only [mem_sdiff, mem_Iic, mem_Ioc, not_le]
      tauto
    rw [← hset, measure_sdiff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top ν _)]
    rw [ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top ν _)]
    rfl
  have hmeas : AEMeasurable (fun x : ℝ => ν (Ioc x β)) (μ.restrict (Ioc α β)) := by
    have hanti : Antitone (fun x : ℝ => ν (Ioc x β)) := fun x₁ x₂ hle =>
      measure_mono (Ioc_subset_Ioc_left hle)
    exact hanti.measurable.aemeasurable
  have hfin : ∀ᵐ x ∂(μ.restrict (Ioc α β)), ν (Ioc x β) < ⊤ :=
    Filter.Eventually.of_forall fun _ => measure_lt_top ν _
  have hint : ∫ x in Ioc α β, ν.real (Iic β) - ν.real (Iic x) ∂μ =
      ∫ x in Ioc α β, (ν (Ioc x β)).toReal ∂μ :=
    setIntegral_congr_fun measurableSet_Ioc hdiff
  rw [hint, integral_toReal hmeas hfin, ← hprod]
  rfl
