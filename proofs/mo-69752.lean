import OMAStatements.S_mo_69752

open Filter Topology OMA.S_mo_69752

namespace OMA.P_mo_69752

private lemma sum_sin_sub_zero {n : ℕ} (x : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, Real.sin (x j - x i) = 0 := by
  have h : ∑ i : Fin n, ∑ j : Fin n, Real.sin (x j - x i) =
      -(∑ i : Fin n, ∑ j : Fin n, Real.sin (x j - x i)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.sin_neg, neg_sub]
  linarith

private lemma reciprocal_balance {n : ℕ} (c : Fin n → ℝ) (ω₀ K₀ Ω : ℝ) (θ : Fin n → ℝ → ℝ)
    (hc : ∀ i, c i ≠ 0) (hsol : IsKuramotoSol c ω₀ K₀ θ)
    (hlim : ∀ i, Tendsto (deriv (θ i)) atTop (𝓝 Ω)) :
    Ω * (∑ i, (c i)⁻¹) = (n : ℝ) * ω₀ := by
  have hconst : ∀ t : ℝ, ∑ i : Fin n, deriv (θ i) t * (c i)⁻¹ = (n : ℝ) * ω₀ := by
    intro t
    have hterm : ∀ i : Fin n,
        deriv (θ i) t * (c i)⁻¹ = ω₀ + K₀ * ∑ j : Fin n, Real.sin (θ j t - θ i t) := by
      intro i
      rw [(hsol i t).deriv, mul_comm (c i), mul_assoc, mul_inv_cancel₀ (hc i), mul_one]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, sum_sin_sub_zero, mul_zero, add_zero]
  have hlim_sum :
      Tendsto (fun t => ∑ i : Fin n, deriv (θ i) t * (c i)⁻¹) atTop
        (𝓝 (∑ i : Fin n, Ω * (c i)⁻¹)) :=
    tendsto_finsetSum Finset.univ fun i _ => (hlim i).mul_const (c i)⁻¹
  have hlim_const :
      Tendsto (fun t => ∑ i : Fin n, deriv (θ i) t * (c i)⁻¹) atTop (𝓝 ((n : ℝ) * ω₀)) := by
    simp only [hconst]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim_sum hlim_const
  rwa [← Finset.mul_sum] at heq

private lemma am_hm_identity {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    ∑ i : Fin n, ∑ j : Fin n, (c i - c j) ^ 2 / (c i * c j) =
      2 * ((∑ i, c i) * (∑ i, (c i)⁻¹) - (n : ℝ) ^ 2) := by
  have hterm : ∀ i j : Fin n,
      (c i - c j) ^ 2 / (c i * c j) = c i * (c j)⁻¹ + c j * (c i)⁻¹ - 2 := by
    intro i j
    have hi : c i ≠ 0 := (hc i).ne'
    have hj : c j ≠ 0 := (hc j).ne'
    field_simp
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, c i * (c j)⁻¹ = (∑ i, c i) * (∑ j, (c j)⁻¹) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have h2 : ∑ i : Fin n, ∑ j : Fin n, c j * (c i)⁻¹ = (∑ i, c i) * (∑ j, (c j)⁻¹) := by
    rw [Finset.sum_comm]
    exact h1
  have h3 : ∑ _i : Fin n, ∑ _j : Fin n, (2 : ℝ) = 2 * (n : ℝ) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h1, h2, h3]
  ring

private lemma part1 :
    ∀ (n : ℕ) (c : Fin n → ℝ) (ω₀ K₀ Ω : ℝ) (θ : Fin n → ℝ → ℝ),
      (∀ i, c i ≠ 0) →
      IsKuramotoSol c ω₀ K₀ θ →
      (∀ i, Tendsto (deriv (θ i)) atTop (𝓝 Ω)) →
      Ω * (∑ i, (c i)⁻¹) = (n : ℝ) * ω₀ ∧
        (0 < ω₀ → (∀ i, 0 < c i) →
          (n : ℝ) * Ω ≤ ∑ i, c i * ω₀ ∧
            ((∃ i j, c i ≠ c j) → (n : ℝ) * Ω < ∑ i, c i * ω₀)) := by
  intro n c ω₀ K₀ Ω θ hc hsol hlim
  have hbal := reciprocal_balance c ω₀ K₀ Ω θ hc hsol hlim
  refine ⟨hbal, fun hω hpos => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨by simp, fun ⟨i, _, _⟩ => Fin.elim0 i⟩
  · have hSpos : 0 < ∑ i : Fin n, (c i)⁻¹ :=
      Finset.sum_pos (fun i _ => inv_pos.mpr (hpos i))
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    have hD_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (c i - c j) ^ 2 / (c i * c j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        div_nonneg (sq_nonneg _) (mul_pos (hpos i) (hpos j)).le
    have hcs : (n : ℝ) ^ 2 ≤ (∑ i, c i) * (∑ i, (c i)⁻¹) := by
      linarith [am_hm_identity c hpos, hD_nonneg]
    have hmul_le : ((n : ℝ) * Ω) * (∑ i, (c i)⁻¹) ≤ (∑ i, c i * ω₀) * (∑ i, (c i)⁻¹) := by
      calc ((n : ℝ) * Ω) * (∑ i, (c i)⁻¹)
          = (n : ℝ) * (Ω * (∑ i, (c i)⁻¹)) := by ring
        _ = (n : ℝ) * ((n : ℝ) * ω₀) := by rw [hbal]
        _ = (n : ℝ) ^ 2 * ω₀ := by ring
        _ ≤ ((∑ i, c i) * (∑ i, (c i)⁻¹)) * ω₀ :=
            mul_le_mul_of_nonneg_right hcs hω.le
        _ = (∑ i, c i * ω₀) * (∑ i, (c i)⁻¹) := by
            rw [← Finset.sum_mul]; ring
    refine ⟨le_of_mul_le_mul_right hmul_le hSpos, fun ⟨i₀, j₀, hne⟩ => ?_⟩
    have hterm_pos : 0 < (c i₀ - c j₀) ^ 2 / (c i₀ * c j₀) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (mul_pos (hpos i₀) (hpos j₀))
    have hD_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, (c i - c j) ^ 2 / (c i * c j) := by
      have hinner :
          (c i₀ - c j₀) ^ 2 / (c i₀ * c j₀) ≤
            ∑ j : Fin n, (c i₀ - c j) ^ 2 / (c i₀ * c j) :=
        Finset.single_le_sum (f := fun j => (c i₀ - c j) ^ 2 / (c i₀ * c j))
          (fun j _ => div_nonneg (sq_nonneg _) (mul_pos (hpos i₀) (hpos j)).le)
          (Finset.mem_univ j₀)
      have houter :
          (∑ j : Fin n, (c i₀ - c j) ^ 2 / (c i₀ * c j)) ≤
            ∑ i : Fin n, ∑ j : Fin n, (c i - c j) ^ 2 / (c i * c j) :=
        Finset.single_le_sum (f := fun i => ∑ j : Fin n, (c i - c j) ^ 2 / (c i * c j))
          (fun i _ => Finset.sum_nonneg fun j _ =>
            div_nonneg (sq_nonneg _) (mul_pos (hpos i) (hpos j)).le) (Finset.mem_univ i₀)
      linarith
    have hcs_lt : (n : ℝ) ^ 2 < (∑ i, c i) * (∑ i, (c i)⁻¹) := by
      linarith [am_hm_identity c hpos, hD_pos]
    have hmul_lt : ((n : ℝ) * Ω) * (∑ i, (c i)⁻¹) < (∑ i, c i * ω₀) * (∑ i, (c i)⁻¹) := by
      calc ((n : ℝ) * Ω) * (∑ i, (c i)⁻¹)
          = (n : ℝ) * (Ω * (∑ i, (c i)⁻¹)) := by ring
        _ = (n : ℝ) * ((n : ℝ) * ω₀) := by rw [hbal]
        _ = (n : ℝ) ^ 2 * ω₀ := by ring
        _ < ((∑ i, c i) * (∑ i, (c i)⁻¹)) * ω₀ :=
            mul_lt_mul_of_pos_right hcs_lt hω
        _ = (∑ i, c i * ω₀) * (∑ i, (c i)⁻¹) := by
            rw [← Finset.sum_mul]; ring
    exact lt_of_mul_lt_mul_right hmul_lt hSpos.le

private lemma part2 :
    ∀ c₁ c₂ ω₀ K₀ : ℝ, 0 < c₁ → 0 < c₂ →
      ((∃ (θ : Fin 2 → ℝ → ℝ) (Ω : ℝ),
        IsKuramotoSol ![c₁, c₂] ω₀ K₀ θ ∧ ∀ i t, HasDerivAt (θ i) Ω t) ↔
        |ω₀ * (c₂ - c₁)| ≤ |K₀| * (c₁ + c₂)) ∧
      (∀ (θ : Fin 2 → ℝ → ℝ) (Ω : ℝ),
        IsKuramotoSol ![c₁, c₂] ω₀ K₀ θ → (∀ i t, HasDerivAt (θ i) Ω t) →
        Ω = 2 * c₁ * c₂ * ω₀ / (c₁ + c₂)) := by
  intro c₁ c₂ ω₀ K₀ hc₁ hc₂
  have hsum_pos : 0 < c₁ + c₂ := by linarith
  have hfreq : ∀ (θ : Fin 2 → ℝ → ℝ) (Ω : ℝ),
      IsKuramotoSol ![c₁, c₂] ω₀ K₀ θ → (∀ i t, HasDerivAt (θ i) Ω t) →
      Ω = 2 * c₁ * c₂ * ω₀ / (c₁ + c₂) := by
    intro θ Ω hsol hconst
    have h0 := (hsol 0 0).unique (hconst 0 0)
    have h1 := (hsol 1 0).unique (hconst 1 0)
    simp [Fin.sum_univ_two] at h0 h1
    have hsin : Real.sin (θ 0 0 - θ 1 0) = -Real.sin (θ 1 0 - θ 0 0) := by
      rw [← Real.sin_neg, neg_sub]
    rw [hsin] at h1
    have hne : c₁ + c₂ ≠ 0 := hsum_pos.ne'
    have h1' : c₂ * Ω = c₁ * c₂ * ω₀ + c₁ * c₂ * K₀ * Real.sin (θ 1 0 - θ 0 0) := by
      linarith [congrArg (c₂ * ·) h0]
    have h2' : c₁ * Ω = c₁ * c₂ * ω₀ - c₁ * c₂ * K₀ * Real.sin (θ 1 0 - θ 0 0) := by
      linarith [congrArg (c₁ * ·) h1]
    have hcomb : (c₁ + c₂) * Ω = 2 * c₁ * c₂ * ω₀ := by linarith
    field_simp
    linarith
  refine ⟨⟨?_, ?_⟩, hfreq⟩
  · rintro ⟨θ, Ω, hsol, hconst⟩
    have h0 := (hsol 0 0).unique (hconst 0 0)
    have h1 := (hsol 1 0).unique (hconst 1 0)
    simp [Fin.sum_univ_two] at h0 h1
    have hsin : Real.sin (θ 0 0 - θ 1 0) = -Real.sin (θ 1 0 - θ 0 0) := by
      rw [← Real.sin_neg, neg_sub]
    rw [hsin] at h1
    have heq : ω₀ * (c₂ - c₁) = K₀ * Real.sin (θ 1 0 - θ 0 0) * (c₁ + c₂) := by linarith
    rw [heq, abs_mul, abs_mul, abs_of_pos hsum_pos]
    have hs : |Real.sin (θ 1 0 - θ 0 0)| ≤ 1 := Real.abs_sin_le_one _
    calc |K₀| * |Real.sin (θ 1 0 - θ 0 0)| * (c₁ + c₂)
        ≤ |K₀| * 1 * (c₁ + c₂) := by
          gcongr
      _ = |K₀| * (c₁ + c₂) := by ring
  · intro hbound
    set Ω : ℝ := 2 * c₁ * c₂ * ω₀ / (c₁ + c₂)
    by_cases hK : K₀ = 0
    · have hzero : ω₀ * (c₂ - c₁) = 0 := by
        have hle : |ω₀ * (c₂ - c₁)| ≤ 0 := by simpa [hK] using hbound
        exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      refine ⟨fun _ t => Ω * t, Ω, ?_, fun i t => by simpa using (hasDerivAt_id t).const_mul Ω⟩
      intro i t
      have hdrv : HasDerivAt (fun t => Ω * t) Ω t := by
        simpa using (hasDerivAt_id t).const_mul Ω
      have hne : c₁ + c₂ ≠ 0 := hsum_pos.ne'
      fin_cases i
      · have hval : c₁ * (ω₀ + K₀ * ∑ j : Fin 2, Real.sin (Ω * t - Ω * t)) = Ω := by
          simp only [hK, zero_mul, add_zero, Ω]
          field_simp
          linarith
        change HasDerivAt (fun t => Ω * t)
          (c₁ * (ω₀ + K₀ * ∑ j : Fin 2, Real.sin (Ω * t - Ω * t))) t
        rw [hval]
        exact hdrv
      · have hval : c₂ * (ω₀ + K₀ * ∑ j : Fin 2, Real.sin (Ω * t - Ω * t)) = Ω := by
          simp only [hK, zero_mul, add_zero, Ω]
          field_simp
          linarith
        change HasDerivAt (fun t => Ω * t)
          (c₂ * (ω₀ + K₀ * ∑ j : Fin 2, Real.sin (Ω * t - Ω * t))) t
        rw [hval]
        exact hdrv
    · set r : ℝ := ω₀ * (c₂ - c₁) / (K₀ * (c₁ + c₂))
      have hKpos : 0 < |K₀| * (c₁ + c₂) := mul_pos (abs_pos.mpr hK) hsum_pos
      have hr_abs : |r| ≤ 1 := by
        rw [abs_div, abs_mul K₀ (c₁ + c₂), abs_of_pos hsum_pos, div_le_one hKpos]
        exact hbound
      have hr_bounds := abs_le.mp hr_abs
      set δ : ℝ := Real.arcsin r
      have hsin_δ : Real.sin δ = r := Real.sin_arcsin hr_bounds.1 hr_bounds.2
      let θ : Fin 2 → ℝ → ℝ := ![fun t => Ω * t, fun t => Ω * t + δ]
      refine ⟨θ, Ω, ?_, ?_⟩
      · intro i t
        have hne : c₁ + c₂ ≠ 0 := hsum_pos.ne'
        fin_cases i
        · have hdrv : HasDerivAt (θ 0) Ω t := by
            simpa [θ] using (hasDerivAt_id t).const_mul Ω
          have hval : c₁ * (ω₀ + K₀ * ∑ j : Fin 2, Real.sin (θ j t - θ 0 t)) = Ω := by
            simp only [Fin.sum_univ_two, θ, Matrix.cons_val_zero, Matrix.cons_val_one,
              sub_self, Real.sin_zero, zero_add, add_sub_cancel_left, hsin_δ, r, Ω]
            field_simp [hK, hne]
            ring
          change HasDerivAt (θ 0) (c₁ * (ω₀ + K₀ * ∑ j : Fin 2, Real.sin (θ j t - θ 0 t))) t
          rw [hval]
          exact hdrv
        · have hdrv : HasDerivAt (θ 1) Ω t := by
            simpa [θ] using ((hasDerivAt_id t).const_mul Ω).add_const δ
          have hval : c₂ * (ω₀ + K₀ * ∑ j : Fin 2, Real.sin (θ j t - θ 1 t)) = Ω := by
            have hsub : Ω * t - (Ω * t + δ) = -δ := by ring
            simp only [Fin.sum_univ_two, θ, Matrix.cons_val_zero, Matrix.cons_val_one,
              sub_self, Real.sin_zero, add_zero, hsub, Real.sin_neg, hsin_δ, r, Ω]
            field_simp [hK, hne]
            ring
          change HasDerivAt (θ 1) (c₂ * (ω₀ + K₀ * ∑ j : Fin 2, Real.sin (θ j t - θ 1 t))) t
          rw [hval]
          exact hdrv
      · intro i t
        fin_cases i
        · simpa [θ] using (hasDerivAt_id t).const_mul Ω
        · simpa [θ] using ((hasDerivAt_id t).const_mul Ω).add_const δ

end OMA.P_mo_69752

theorem OMA.solution : type_of% @OMA.S_mo_69752.main :=
  ⟨OMA.P_mo_69752.part1, OMA.P_mo_69752.part2⟩
