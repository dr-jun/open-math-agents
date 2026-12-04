import OMAStatements.S_arxiv_2005_08162

-- Credit: @dr-jun
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08162.main := by
  intro K _ δ t₁ t₂ l₁ l₂ hδ ht det x
  have hdet : det ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hδ) ht
  constructor
  · rintro ⟨h1, h2⟩
    simp only [OMA.S_arxiv_2005_08162.closureBracket] at h1 h2
    ext
    · rw [eq_div_iff hdet]
      dsimp [det]
      linear_combination (t₂.1 + t₂.2 * δ) * h1 - (t₁.1 + t₁.2 * δ) * h2
    · rw [eq_div_iff hdet]
      dsimp [det]
      linear_combination -(t₂.1 * δ + t₂.2) * h1 + (t₁.1 * δ + t₁.2) * h2
  · rintro rfl
    simp only [OMA.S_arxiv_2005_08162.closureBracket]
    constructor
    · field_simp [hdet]
      dsimp [det]
      ring
    · field_simp [hdet]
      dsimp [det]
      ring
