import OMAStatements.S_arxiv_2609_26327

open OMA.S_arxiv_2609_26327

private lemma d3 {g : ℝ → ℝ} (a b c d x : ℝ)
    (hg : ∀ t, g t = a * t ^ 3 + b * t ^ 2 + c * t + d) :
    deriv g x = 3 * a * x ^ 2 + 2 * b * x + c := by
  rw [funext hg]
  exact (((((hasDerivAt_pow 3 x).const_mul a).add ((hasDerivAt_pow 2 x).const_mul b)).add
    ((hasDerivAt_id x).const_mul c)).add_const d).congr_deriv (by ring) |>.deriv

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_26327.main := by
  intro δ β₂ γ₂ α₂ γ₁ β₁ α₁ hδ hβ₂ hγ₂ hα₂ hγ₁
  have hγ : γ₂ ≠ 0 := hγ₂.ne'
  have hβ : β₂ ≠ 0 := hβ₂.ne'
  have hd : δ + 1 / 2 ≠ 0 := by positivity
  have hd2 : 2 * δ + 1 ≠ 0 := by positivity
  have hfM : ∀ M, deriv (fun t => f δ β₂ γ₂ t (β₂ / (4 * γ₂))) M =
      3 * β₂ * M ^ 2 + 2 * (β₂ * (δ - 1)) * M + (β₂ / 4 - β₂ * δ) := fun M =>
    d3 β₂ (β₂ * (δ - 1)) (β₂ / 4 - β₂ * δ) (δ * β₂ / 4) M fun t => by unfold f; field_simp; ring
  refine ⟨⟨by unfold f; field_simp; ring,
    by rw [hfM]; ring,
    by rw [d3 0 0 (γ₂ * (δ + 1 / 2)) (-(1 / 4) * β₂ * (δ + 1 / 2)) (β₂ / (4 * γ₂))
      fun t => by unfold f; ring]; ring,
    by positivity,
    by rw [funext hfM, d3 0 (3 * β₂) (2 * (β₂ * (δ - 1))) (β₂ / 4 - β₂ * δ) (1 / 2)
      fun t => by ring]; ring,
    by positivity⟩,
    ⟨by unfold snBeta; field_simp; ring, fun h0 h1 => ?_⟩, ?_⟩
  · rw [d3 γ₁ (β₁ - α₂ + (δ - 1) * γ₁) (β₁ * (δ - 1) + α₂ - δ * γ₁ + α₁ * γ₂ / β₂)
      (α₁ * γ₂ * δ / β₂ - β₁ * δ) (1 / 2) fun t => by unfold H; ring] at h1
    unfold H at h0
    rw [eq_div_iff (by positivity)]
    linear_combination (-4 : ℝ) * h0 + (4 * (1 / 2 + δ)) * h1
  · unfold H
    constructor <;> intro h
    · field_simp at h ⊢; linarith
    · rw [h]; field_simp; ring
