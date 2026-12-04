import OMAStatements.S_arxiv_2410_04443

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

-- Credit: @dr-jun
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_04443.main) := by
  intro hmain
  let p₁ : OMA.S_arxiv_2410_04443.Parameters := ⟨0, 1, 0, 0, 1, 1⟩
  let p₂ : OMA.S_arxiv_2410_04443.Parameters := ⟨1, 1, 0, 0, 1, 1⟩
  have hp₁ : p₁.Admissible := ⟨zero_lt_one, zero_lt_one, zero_lt_one⟩
  have hp₂ : p₂.Admissible := ⟨zero_lt_one, zero_lt_one, zero_lt_one⟩
  obtain ⟨estimate, hcons⟩ := hmain 1 1 zero_lt_one zero_lt_one p₁ hp₁
  have hobs : ∀ p : OMA.S_arxiv_2410_04443.Parameters,
      p.slope = 0 → p.intercept = 0 → p.observationSD = 1 →
      OMA.S_arxiv_2410_04443.observationLaw 1 1 p =
        Measure.infinitePi (fun _ : ℕ => gaussianReal 0 (1 ^ 2)) := by
    intro p hs hi hsd
    have hfun : OMA.S_arxiv_2410_04443.observations 1 p =
        fun z : OMA.S_arxiv_2410_04443.Paths => z.2.2 := by
      funext z n
      simp [OMA.S_arxiv_2410_04443.observations, hs, hi]
    rw [OMA.S_arxiv_2410_04443.observationLaw, hfun, OMA.S_arxiv_2410_04443.pathMeasure]
    have hcomp : (fun z : OMA.S_arxiv_2410_04443.Paths => z.2.2) = Prod.snd ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_snd]
    simp [hsd]
  have hlaw₁ : OMA.S_arxiv_2410_04443.observationLaw 1 1 p₁ =
      Measure.infinitePi (fun _ : ℕ => gaussianReal 0 (1 ^ 2)) := hobs p₁ rfl rfl rfl
  have hlaw₂ : OMA.S_arxiv_2410_04443.observationLaw 1 1 p₂ =
      Measure.infinitePi (fun _ : ℕ => gaussianReal 0 (1 ^ 2)) := hobs p₂ rfl rfl rfl
  have h1 := hcons p₁ hp₁
  have h2 := hcons p₂ hp₂
  rw [hlaw₁] at h1
  rw [hlaw₂] at h2
  have hboth := h1.and h2
  obtain ⟨y, hy1, hy2⟩ := hboth.exists
  have heq := tendsto_nhds_unique hy1.2 hy2.2
  have h01 : (0 : ℝ) = 1 := congr_arg Prod.fst heq
  norm_num at h01
