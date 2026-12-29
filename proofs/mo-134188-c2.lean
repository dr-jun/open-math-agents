import OMAStatements.S_mo_134188_c2

namespace OMA.P_mo_134188_c2

open Filter Topology BigOperators
open OMA.S_mo_134188_c2

private abbrev HasSupport {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ) : Prop :=
  ∃ B : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ B i j) ∧ (∀ i j, 0 < B i j ↔ 0 < φ i j) ∧
    (∀ i, ∑ j, B i j = X i) ∧ (∀ j, ∑ i, B i j = X j)

private lemma exists_pos_col {n : ℕ} {φ : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → ℝ}
    (hX : ∀ i, 0 < X i) (hB : HasSupport φ X) (i : Fin n) : ∃ j, 0 < φ i j := by
  obtain ⟨B, hB0, hBpos, hrow, _⟩ := hB
  by_contra h
  push Not at h
  have hz : ∀ j, B i j = 0 := fun j => le_antisymm
    (by by_contra hpos; push Not at hpos; exact not_lt.mpr (h j) ((hBpos i j).mp hpos)) (hB0 i j)
  have := hrow i
  simp [hz] at this
  linarith [hX i]

private lemma exists_pos_row {n : ℕ} {φ : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → ℝ}
    (hX : ∀ i, 0 < X i) (hB : HasSupport φ X) (j : Fin n) : ∃ i, 0 < φ i j := by
  obtain ⟨B, hB0, hBpos, _, hcol⟩ := hB
  by_contra h
  push Not at h
  have hz : ∀ i, B i j = 0 := fun i => le_antisymm
    (by by_contra hpos; push Not at hpos; exact not_lt.mpr (h i) ((hBpos i j).mp hpos)) (hB0 i j)
  have := hcol j
  simp [hz] at this
  linarith [hX j]

private lemma rowUpdate_pos {n : ℕ} {φ : Matrix (Fin n) (Fin n) ℝ} {X Ω : Fin n → ℝ}
    (hφ : ∀ i j, 0 ≤ φ i j) (hX : ∀ i, 0 < X i) (hB : HasSupport φ X)
    (hΩ : ∀ j, 0 < Ω j) (i : Fin n) : 0 < rowUpdate φ X Ω i := by
  obtain ⟨j₀, hj₀⟩ := exists_pos_col hX hB i
  unfold rowUpdate
  exact Finset.sum_pos' (fun l _ => div_nonneg (mul_nonneg (hφ i l) (hX l).le) (hΩ l).le)
    ⟨j₀, Finset.mem_univ _, div_pos (mul_pos hj₀ (hX j₀)) (hΩ j₀)⟩

private lemma colUpdate_pos {n : ℕ} {φ : Matrix (Fin n) (Fin n) ℝ} {X Φ : Fin n → ℝ}
    (hφ : ∀ i j, 0 ≤ φ i j) (hX : ∀ i, 0 < X i) (hB : HasSupport φ X)
    (hΦ : ∀ i, 0 < Φ i) (j : Fin n) : 0 < colUpdate φ X Φ j := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_row hX hB j
  unfold colUpdate
  exact Finset.sum_pos' (fun l _ => div_nonneg (mul_nonneg (hφ l j) (hX l).le) (hΦ l).le)
    ⟨i₀, Finset.mem_univ _, div_pos (mul_pos hi₀ (hX i₀)) (hΦ i₀)⟩

private lemma iter_pos {n : ℕ} {φ : Matrix (Fin n) (Fin n) ℝ} {X Ω₀ : Fin n → ℝ}
    (hφ : ∀ i j, 0 ≤ φ i j) (hX : ∀ i, 0 < X i) (hB : HasSupport φ X)
    (hΩ₀ : ∀ j, 0 < Ω₀ j) (k : ℕ) : ∀ j, 0 < iter φ X Ω₀ k j := by
  induction k with
  | zero => exact hΩ₀
  | succ k ih => exact colUpdate_pos hφ hX hB (rowUpdate_pos hφ hX hB ih)

private lemma klTerm_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ (t - 1) - Real.log t := by
  linarith [Real.log_le_sub_one_of_pos ht]

private lemma tendsto_one_of_klTerm_tendsto_zero {u : ℕ → ℝ} (hpos : ∀ k, 0 < u k)
    (h : Tendsto (fun k => (u k - 1) - Real.log (u k)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  set δ := min (ε / 2) (1 / 2) with hδ_def
  have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hf_lo : 0 < ((1 - δ) - 1) - Real.log (1 - δ) := by
    have hlt := Real.log_lt_sub_one_of_pos (show 0 < 1 - δ by linarith) (by linarith)
    linarith
  have hf_hi : 0 < ((1 + δ) - 1) - Real.log (1 + δ) := by
    have hlt := Real.log_lt_sub_one_of_pos (show 0 < 1 + δ by linarith) (by linarith)
    linarith
  set η := min (((1 - δ) - 1) - Real.log (1 - δ)) (((1 + δ) - 1) - Real.log (1 + δ))
  obtain ⟨N, hN⟩ := h η (lt_min hf_lo hf_hi)
  refine ⟨N, fun k hk => ?_⟩
  have hfk : (u k - 1) - Real.log (u k) < η := by
    have := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (klTerm_nonneg (hpos k))] at this
    exact this
  rw [Real.dist_eq, abs_lt]
  constructor
  · by_contra hle; push Not at hle
    have hmono : ((1 - δ) - 1) - Real.log (1 - δ) ≤ (u k - 1) - Real.log (u k) := by
      have ht := Real.log_le_sub_one_of_pos (div_pos (hpos k) (by linarith : 0 < 1 - δ))
      rw [Real.log_div (hpos k).ne' (by linarith : (1 - δ) ≠ 0)] at ht
      have : u k / (1 - δ) - 1 ≤ u k - (1 - δ) := by
        have h3 : u k / (1 - δ) - 1 = (u k - (1 - δ)) / (1 - δ) := by
          have hne : (1 - δ) ≠ 0 := by linarith
          field_simp [hne]
        rw [h3, div_le_iff₀ (by linarith : 0 < 1 - δ)]
        nlinarith
      linarith
    linarith [min_le_left (((1 - δ) - 1) - Real.log (1 - δ)) (((1 + δ) - 1) - Real.log (1 + δ))]
  · by_contra hge; push Not at hge
    have hmono : ((1 + δ) - 1) - Real.log (1 + δ) ≤ (u k - 1) - Real.log (u k) := by
      have ht := Real.log_le_sub_one_of_pos (div_pos (hpos k) (by linarith : 0 < 1 + δ))
      rw [Real.log_div (hpos k).ne' (by linarith : (1 + δ) ≠ 0)] at ht
      have : u k / (1 + δ) - 1 ≤ u k - (1 + δ) := by
        have h3 : u k / (1 + δ) - 1 = (u k - (1 + δ)) / (1 + δ) := by
          have hne : (1 + δ) ≠ 0 := by linarith
          field_simp [hne]
        rw [h3]
        exact div_le_self (by linarith) (by linarith)
      linarith
    linarith [min_le_right (((1 - δ) - 1) - Real.log (1 - δ)) (((1 + δ) - 1) - Real.log (1 + δ))]

private lemma klTerm_bdd {t M : ℝ} (ht : 0 < t) (_hM : 0 ≤ M)
    (h : (t - 1) - Real.log t ≤ M) :
    Real.exp (-(M + 1)) ≤ t ∧ t ≤ 2 * (M + 2) := by
  constructor
  · have hlog : Real.log t ≥ -(M + 1) := by linarith
    calc Real.exp (-(M + 1)) ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr hlog
      _ = t := Real.exp_log ht
  · have ht2 : Real.log (t / 2) ≤ t / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hlog : Real.log t ≤ t / 2 + Real.log 2 - 1 := by
      rw [Real.log_div ht.ne' (by norm_num)] at ht2
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith

private lemma kl_div_eq {n : ℕ} {φ : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB0 : ∀ i j, 0 ≤ B i j)
    (hBpos : ∀ i j, 0 < B i j ↔ 0 < φ i j)
    (hrow : ∀ i, ∑ j, B i j = X i) (hcol : ∀ j, ∑ i, B i j = X j)
    {Φ Ω : Fin n → ℝ} (hΦ : ∀ i, 0 < Φ i) (hΩ : ∀ j, 0 < Ω j)
    (hX : ∀ i, 0 < X i) :
    (∑ i, ∑ j, if 0 < φ i j then B i j * Real.log (B i j * Φ i * Ω j / (φ i j * X i * X j)) else 0) =
      (∑ i, ∑ j, if 0 < φ i j then B i j * Real.log (B i j / (φ i j * X i * X j)) else 0) +
      (∑ i, X i * Real.log (Φ i)) + (∑ j, X j * Real.log (Ω j)) := by
  have hBij0 : ∀ i j, ¬ (0 < φ i j) → B i j = 0 := fun i j h =>
    le_antisymm (by by_contra hp; push Not at hp; exact h ((hBpos i j).mp hp)) (hB0 i j)
  have hsplit : ∀ i j,
      (if 0 < φ i j then B i j * Real.log (B i j * Φ i * Ω j / (φ i j * X i * X j)) else 0) =
      (if 0 < φ i j then B i j * Real.log (B i j / (φ i j * X i * X j)) else 0) +
      B i j * Real.log (Φ i) + B i j * Real.log (Ω j) := by
    intro i j
    split_ifs with hp
    · have hBp := (hBpos i j).mpr hp
      have heq : B i j * Φ i * Ω j / (φ i j * X i * X j) =
          (B i j / (φ i j * X i * X j)) * Φ i * Ω j := by ring
      rw [heq, Real.log_mul (mul_ne_zero (div_ne_zero hBp.ne' (mul_ne_zero (mul_ne_zero hp.ne' (hX i).ne') (hX j).ne')) (hΦ i).ne') (hΩ j).ne',
          Real.log_mul (div_ne_zero hBp.ne' (mul_ne_zero (mul_ne_zero hp.ne' (hX i).ne') (hX j).ne')) (hΦ i).ne']
      ring
    · simp [hBij0 i j hp]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : ∑ i, ∑ j, B i j * Real.log (Φ i) = ∑ i, X i * Real.log (Φ i) := by
    congr 1; ext i; rw [← Finset.sum_mul, hrow i]
  have h2 : ∑ i, ∑ j, B i j * Real.log (Ω j) = ∑ j, X j * Real.log (Ω j) := by
    rw [Finset.sum_comm]; congr 1; ext j; rw [← Finset.sum_mul, hcol j]
  rw [h1, h2]

private lemma kl_div_eq_klTerm {n : ℕ} {φ : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB0 : ∀ i j, 0 ≤ B i j)
    (hBpos : ∀ i j, 0 < B i j ↔ 0 < φ i j)
    (hrow : ∀ i, ∑ j, B i j = X i) (hφ : ∀ i j, 0 ≤ φ i j) (hX : ∀ i, 0 < X i)
    {Φ Ω : Fin n → ℝ} (hΦ : ∀ i, 0 < Φ i) (hΩ : ∀ j, 0 < Ω j)
    (hrowP : ∀ i, Φ i = rowUpdate φ X Ω i) :
    (∑ i, ∑ j, if 0 < φ i j then B i j * Real.log (B i j * Φ i * Ω j / (φ i j * X i * X j)) else 0) =
      ∑ i, ∑ j, if 0 < φ i j then
        B i j * (((φ i j * X i * X j / (Φ i * Ω j)) / B i j - 1) -
          Real.log ((φ i j * X i * X j / (Φ i * Ω j)) / B i j))
      else 0 := by
  have hBij0 : ∀ i j, ¬ (0 < φ i j) → B i j = 0 := fun i j h =>
    le_antisymm (by by_contra hp; push Not at hp; exact h ((hBpos i j).mp hp)) (hB0 i j)
  have hsumP : ∑ i, ∑ j, (if 0 < φ i j then φ i j * X i * X j / (Φ i * Ω j) else 0) =
      ∑ i, X i := by
    congr 1; ext i
    have : ∀ j, (if 0 < φ i j then φ i j * X i * X j / (Φ i * Ω j) else 0) =
        (X i / Φ i) * (φ i j * X j / Ω j) := by
      intro j
      split_ifs with hp
      · ring
      · have : φ i j = 0 := le_antisymm (not_lt.mp hp) (hφ i j)
        simp [this]
    simp_rw [this, ← Finset.mul_sum]
    have := hrowP i
    unfold rowUpdate at this
    rw [← this, div_mul_cancel₀ _ (hΦ i).ne']
  have hsumB : ∑ i, ∑ j, (if 0 < φ i j then B i j else 0) = ∑ i, X i := by
    congr 1; ext i
    have : ∀ j, (if 0 < φ i j then B i j else 0) = B i j := by
      intro j; split_ifs with hp
      · rfl
      · exact (hBij0 i j hp).symm
    simp_rw [this, hrow i]
  have hrew : ∀ i j,
      (if 0 < φ i j then
        B i j * (((φ i j * X i * X j / (Φ i * Ω j)) / B i j - 1) -
          Real.log ((φ i j * X i * X j / (Φ i * Ω j)) / B i j))
      else 0) =
      (if 0 < φ i j then φ i j * X i * X j / (Φ i * Ω j) else 0) -
      (if 0 < φ i j then B i j else 0) +
      (if 0 < φ i j then B i j * Real.log (B i j * Φ i * Ω j / (φ i j * X i * X j)) else 0) := by
    intro i j
    split_ifs with hp
    · have hBp := (hBpos i j).mpr hp
      have hinv : ((φ i j * X i * X j / (Φ i * Ω j)) / B i j)⁻¹ =
          B i j * Φ i * Ω j / (φ i j * X i * X j) := by
        field_simp [hBp.ne', hp.ne', (hX i).ne', (hX j).ne', (hΦ i).ne', (hΩ j).ne']
      rw [← hinv, Real.log_inv]
      field_simp [hBp.ne']
      ring
    · simp
  simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumP, hsumB]
  ring

private lemma kl_div_nonneg {n : ℕ} {φ : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB0 : ∀ i j, 0 ≤ B i j)
    (hBpos : ∀ i j, 0 < B i j ↔ 0 < φ i j)
    (hrow : ∀ i, ∑ j, B i j = X i) (hφ : ∀ i j, 0 ≤ φ i j) (hX : ∀ i, 0 < X i)
    {Φ Ω : Fin n → ℝ} (hΦ : ∀ i, 0 < Φ i) (hΩ : ∀ j, 0 < Ω j)
    (hrowP : ∀ i, Φ i = rowUpdate φ X Ω i) :
    0 ≤ ∑ i, ∑ j, if 0 < φ i j then B i j * Real.log (B i j * Φ i * Ω j / (φ i j * X i * X j)) else 0 := by
  rw [kl_div_eq_klTerm hB0 hBpos hrow hφ hX hΦ hΩ hrowP]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs with hp
  · have hBp := (hBpos i j).mpr hp
    exact mul_nonneg hBp.le (klTerm_nonneg (div_pos (div_pos (mul_pos (mul_pos hp (hX i)) (hX j)) (mul_pos (hΦ i) (hΩ j))) hBp))
  · exact le_rfl

private lemma step_col_sum_eq {n : ℕ} {φ : Matrix (Fin n) (Fin n) ℝ} {X Φ Ω : Fin n → ℝ}
    (_hΦ : ∀ i, 0 < Φ i) (_hΩ : ∀ j, 0 < Ω j) (_hX : ∀ i, 0 < X i) (j : Fin n) :
    X j * (colUpdate φ X Φ j / Ω j) = ∑ i, φ i j * X i * X j / (Φ i * Ω j) := by
  unfold colUpdate
  rw [Finset.sum_div, Finset.mul_sum]
  congr 1; ext i; ring

private lemma step_row_sum_eq {n : ℕ} {φ : Matrix (Fin n) (Fin n) ℝ} {X Φ Ω : Fin n → ℝ}
    (_hΦ : ∀ i, 0 < Φ i) (_hΩ : ∀ j, 0 < Ω j) (_hX : ∀ i, 0 < X i) (i : Fin n) :
    X i * (rowUpdate φ X Ω i / Φ i) = ∑ j, φ i j * X i * X j / (Φ i * Ω j) := by
  unfold rowUpdate
  rw [Finset.sum_div, Finset.mul_sum]
  congr 1; ext j; ring

private def BipartiteRel {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ) :
    Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop
  | Sum.inl i, Sum.inr j => 0 < φ i j
  | Sum.inr j, Sum.inl i => 0 < φ i j
  | _, _ => False

private lemma part_two {n : ℕ} {φ : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → ℝ}
    (hφ : ∀ i j, 0 ≤ φ i j) (hX : ∀ i, 0 < X i) (hB : HasSupport φ X)
    (Ω₀ : Fin n → ℝ) (hΩ₀ : ∀ j, 0 < Ω₀ j) :
    ∃ Φ Ω, IsPosSolution φ X Φ Ω ∧
      Tendsto (fun k => rowUpdate φ X (iter φ X Ω₀ k)) atTop (𝓝 Φ) ∧
      Tendsto (iter φ X Ω₀) atTop (𝓝 Ω) := by
  obtain ⟨B, hB0, hBpos, hBrow, hBcol⟩ := hB
  have hB' : HasSupport φ X := ⟨B, hB0, hBpos, hBrow, hBcol⟩
  set Ωs : ℕ → Fin n → ℝ := iter φ X Ω₀
  set Φs : ℕ → Fin n → ℝ := fun k => rowUpdate φ X (Ωs k)
  have hΩpos : ∀ k j, 0 < Ωs k j := fun k j => iter_pos hφ hX hB' hΩ₀ k j
  have hΦpos : ∀ k i, 0 < Φs k i := fun k i => rowUpdate_pos hφ hX hB' (hΩpos k) i
  have hΩsucc : ∀ k, Ωs (k + 1) = colUpdate φ X (Φs k) := fun k => rfl
  -- Kl divergence D k
  let C_B : ℝ := ∑ i, ∑ j, if 0 < φ i j then B i j * Real.log (B i j / (φ i j * X i * X j)) else 0
  let D : ℕ → ℝ := fun k =>
    ∑ i, ∑ j, if 0 < φ i j then B i j * Real.log (B i j * Φs k i * Ωs k j / (φ i j * X i * X j)) else 0
  have hD_eq : ∀ k, D k = C_B + (∑ i, X i * Real.log (Φs k i)) + (∑ j, X j * Real.log (Ωs k j)) :=
    fun k => kl_div_eq hB0 hBpos hBrow hBcol (hΦpos k) (hΩpos k) hX
  have hD_nn : ∀ k, 0 ≤ D k := fun k => kl_div_nonneg hB0 hBpos hBrow hφ hX (hΦpos k) (hΩpos k) (fun _ => rfl)
  -- Per-component monotonicity
  let R := Relation.EqvGen (BipartiteRel φ)
  have : DecidableRel R := Classical.decRel R
  have hcomp_sum : ∀ (S : Finset (Fin n)) (T : Finset (Fin n)),
      (∀ i j, 0 < φ i j → (i ∈ S ↔ j ∈ T)) →
      ∑ i ∈ S, X i = ∑ j ∈ T, X j := by
    intro S T hST
    have h1 : ∑ i ∈ S, X i = ∑ i ∈ S, ∑ j ∈ T, B i j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hBrow i]
      refine (Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_).symm
      by_contra hne
      have hp : 0 < B i j := lt_of_le_of_ne (hB0 i j) (Ne.symm hne)
      exact hj ((hST i j ((hBpos i j).mp hp)).mp hi)
    have h2 : ∑ j ∈ T, X j = ∑ j ∈ T, ∑ i ∈ S, B i j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← hBcol j]
      refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).symm
      by_contra hne
      have hp : 0 < B i j := lt_of_le_of_ne (hB0 i j) (Ne.symm hne)
      exact hi ((hST i j ((hBpos i j).mp hp)).mpr hj)
    rw [h1, h2, Finset.sum_comm]
  have hΩ_step_comp : ∀ (S T : Finset (Fin n)),
      (∀ i j, 0 < φ i j → (i ∈ S ↔ j ∈ T)) → ∀ k,
      ∑ j ∈ T, X j * Real.log (Ωs (k + 1) j) - ∑ j ∈ T, X j * Real.log (Ωs k j) =
      - ∑ j ∈ T, X j * ((Ωs (k + 1) j / Ωs k j - 1) - Real.log (Ωs (k + 1) j / Ωs k j)) := by
    intro S T hST k
    have hsum_ratio : ∑ j ∈ T, X j * (Ωs (k + 1) j / Ωs k j) = ∑ j ∈ T, X j := by
      have h1 : ∑ j ∈ T, X j * (Ωs (k + 1) j / Ωs k j) =
          ∑ j ∈ T, ∑ i, φ i j * X i * X j / (Φs k i * Ωs k j) :=
        Finset.sum_congr rfl fun j _ => step_col_sum_eq (hΦpos k) (hΩpos k) hX j
      rw [h1]
      have h2 : ∑ j ∈ T, ∑ i, φ i j * X i * X j / (Φs k i * Ωs k j) =
          ∑ j ∈ T, ∑ i ∈ S, φ i j * X i * X j / (Φs k i * Ωs k j) := by
        refine Finset.sum_congr rfl fun j hj => (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).symm
        have : φ i j = 0 := le_antisymm (by by_contra hp; push Not at hp; exact hi ((hST i j hp).mpr hj)) (hφ i j)
        simp [this]
      rw [h2, Finset.sum_comm]
      have h3 : ∑ i ∈ S, ∑ j ∈ T, φ i j * X i * X j / (Φs k i * Ωs k j) =
          ∑ i ∈ S, ∑ j, φ i j * X i * X j / (Φs k i * Ωs k j) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_
        have : φ i j = 0 := le_antisymm (by by_contra hp; push Not at hp; exact hj ((hST i j hp).mp hi)) (hφ i j)
        simp [this]
      rw [h3]
      have h4 : ∑ i ∈ S, ∑ j, φ i j * X i * X j / (Φs k i * Ωs k j) = ∑ i ∈ S, X i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← step_row_sum_eq (hΦpos k) (hΩpos k) hX i]
        change X i * (Φs k i / Φs k i) = X i
        rw [div_self (hΦpos k i).ne', mul_one]
      rw [h4, hcomp_sum S T hST]
    have hlog_eq : ∑ j ∈ T, X j * Real.log (Ωs (k + 1) j) - ∑ j ∈ T, X j * Real.log (Ωs k j) =
        ∑ j ∈ T, X j * Real.log (Ωs (k + 1) j / Ωs k j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.log_div (hΩpos (k + 1) j).ne' (hΩpos k j).ne']; ring
    rw [hlog_eq]
    have hzero : ∑ j ∈ T, X j * (Ωs (k + 1) j / Ωs k j - 1) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_ratio, sub_self]
    have : ∑ j ∈ T, X j * ((Ωs (k + 1) j / Ωs k j - 1) - Real.log (Ωs (k + 1) j / Ωs k j)) =
        ∑ j ∈ T, X j * (Ωs (k + 1) j / Ωs k j - 1) - ∑ j ∈ T, X j * Real.log (Ωs (k + 1) j / Ωs k j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hΦ_step_comp : ∀ (S T : Finset (Fin n)),
      (∀ i j, 0 < φ i j → (i ∈ S ↔ j ∈ T)) → ∀ k,
      ∑ i ∈ S, X i * Real.log (Φs (k + 1) i) - ∑ i ∈ S, X i * Real.log (Φs k i) =
      - ∑ i ∈ S, X i * ((Φs (k + 1) i / Φs k i - 1) - Real.log (Φs (k + 1) i / Φs k i)) := by
    intro S T hST k
    have hsum_ratio : ∑ i ∈ S, X i * (Φs (k + 1) i / Φs k i) = ∑ i ∈ S, X i := by
      have h1 : ∑ i ∈ S, X i * (Φs (k + 1) i / Φs k i) =
          ∑ i ∈ S, ∑ j, φ i j * X i * X j / (Φs k i * Ωs (k + 1) j) :=
        Finset.sum_congr rfl fun i _ => step_row_sum_eq (hΦpos k) (hΩpos (k + 1)) hX i
      rw [h1]
      have h2 : ∑ i ∈ S, ∑ j, φ i j * X i * X j / (Φs k i * Ωs (k + 1) j) =
          ∑ i ∈ S, ∑ j ∈ T, φ i j * X i * X j / (Φs k i * Ωs (k + 1) j) := by
        refine Finset.sum_congr rfl fun i hi => (Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_).symm
        have : φ i j = 0 := le_antisymm (by by_contra hp; push Not at hp; exact hj ((hST i j hp).mp hi)) (hφ i j)
        simp [this]
      rw [h2, Finset.sum_comm]
      have h3 : ∑ j ∈ T, ∑ i ∈ S, φ i j * X i * X j / (Φs k i * Ωs (k + 1) j) =
          ∑ j ∈ T, ∑ i, φ i j * X i * X j / (Φs k i * Ωs (k + 1) j) := by
        refine Finset.sum_congr rfl fun j hj => Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
        have : φ i j = 0 := le_antisymm (by by_contra hp; push Not at hp; exact hi ((hST i j hp).mpr hj)) (hφ i j)
        simp [this]
      rw [h3]
      have h4 : ∑ j ∈ T, ∑ i, φ i j * X i * X j / (Φs k i * Ωs (k + 1) j) = ∑ j ∈ T, X j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← step_col_sum_eq (hΦpos k) (hΩpos (k + 1)) hX j]
        change X j * (Ωs (k + 1) j / Ωs (k + 1) j) = X j
        rw [div_self (hΩpos (k + 1) j).ne', mul_one]
      rw [h4, ← hcomp_sum S T hST]
    have hlog_eq : ∑ i ∈ S, X i * Real.log (Φs (k + 1) i) - ∑ i ∈ S, X i * Real.log (Φs k i) =
        ∑ i ∈ S, X i * Real.log (Φs (k + 1) i / Φs k i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.log_div (hΦpos (k + 1) i).ne' (hΦpos k i).ne']; ring
    rw [hlog_eq]
    have hzero : ∑ i ∈ S, X i * (Φs (k + 1) i / Φs k i - 1) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_ratio, sub_self]
    have : ∑ i ∈ S, X i * ((Φs (k + 1) i / Φs k i - 1) - Real.log (Φs (k + 1) i / Φs k i)) =
        ∑ i ∈ S, X i * (Φs (k + 1) i / Φs k i - 1) - ∑ i ∈ S, X i * Real.log (Φs (k + 1) i / Φs k i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  -- Global monotonicity on univ
  have huniv_ST : ∀ i j, 0 < φ i j → (i ∈ (Finset.univ : Finset (Fin n)) ↔ j ∈ (Finset.univ : Finset (Fin n))) :=
    fun _ _ _ => by simp
  have hΩ_anti : Antitone (fun k => ∑ j, X j * Real.log (Ωs k j)) :=
    antitone_nat_of_succ_le fun k => by
      have h := hΩ_step_comp Finset.univ Finset.univ huniv_ST k
      have hnn : 0 ≤ ∑ j, X j * ((Ωs (k + 1) j / Ωs k j - 1) - Real.log (Ωs (k + 1) j / Ωs k j)) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hX j).le (klTerm_nonneg (div_pos (hΩpos (k + 1) j) (hΩpos k j)))
      linarith
  have hΦ_anti : Antitone (fun k => ∑ i, X i * Real.log (Φs k i)) :=
    antitone_nat_of_succ_le fun k => by
      have h := hΦ_step_comp Finset.univ Finset.univ huniv_ST k
      have hnn : 0 ≤ ∑ i, X i * ((Φs (k + 1) i / Φs k i - 1) - Real.log (Φs (k + 1) i / Φs k i)) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hX i).le (klTerm_nonneg (div_pos (hΦpos (k + 1) i) (hΦpos k i)))
      linarith
  have hD_anti : Antitone D := fun a b hab => by
    rw [hD_eq a, hD_eq b]
    linarith [hΦ_anti hab, hΩ_anti hab]
  have hΩ_bdd : BddBelow (Set.range (fun k => ∑ j, X j * Real.log (Ωs k j))) :=
    ⟨-C_B - ∑ i, X i * Real.log (Φs 0 i), by
      rintro _ ⟨k, rfl⟩
      linarith [hD_nn k, hD_eq k, hΦ_anti (Nat.zero_le k)]⟩
  have hΦ_bdd : BddBelow (Set.range (fun k => ∑ i, X i * Real.log (Φs k i))) :=
    ⟨-C_B - ∑ j, X j * Real.log (Ωs 0 j), by
      rintro _ ⟨k, rfl⟩
      linarith [hD_nn k, hD_eq k, hΩ_anti (Nat.zero_le k)]⟩
  let LΩ : ℝ := ⨅ k, ∑ j, X j * Real.log (Ωs k j)
  have hLΩ : Tendsto (fun k => ∑ j, X j * Real.log (Ωs k j)) atTop (𝓝 LΩ) :=
    tendsto_atTop_ciInf hΩ_anti hΩ_bdd
  -- Ratios tend to 1
  have hΩ_ratio_tendsto : ∀ j, Tendsto (fun k => Ωs (k + 1) j / Ωs k j) atTop (𝓝 1) := by
    intro j
    refine tendsto_one_of_klTerm_tendsto_zero (fun k => div_pos (hΩpos (k + 1) j) (hΩpos k j)) ?_
    have hdiff : Tendsto (fun k => ∑ l, X l * ((Ωs (k + 1) l / Ωs k l - 1) - Real.log (Ωs (k + 1) l / Ωs k l))) atTop (𝓝 0) := by
      have : Tendsto (fun k => (∑ l, X l * Real.log (Ωs k l)) - (∑ l, X l * Real.log (Ωs (k + 1) l))) atTop (𝓝 (LΩ - LΩ)) :=
        hLΩ.sub (hLΩ.comp (tendsto_add_atTop_nat 1))
      rw [sub_self] at this
      exact this.congr fun k => by linarith [hΩ_step_comp Finset.univ Finset.univ huniv_ST k]
    have hle : ∀ k, 0 ≤ X j * ((Ωs (k + 1) j / Ωs k j - 1) - Real.log (Ωs (k + 1) j / Ωs k j)) ∧
        X j * ((Ωs (k + 1) j / Ωs k j - 1) - Real.log (Ωs (k + 1) j / Ωs k j)) ≤
        ∑ l, X l * ((Ωs (k + 1) l / Ωs k l - 1) - Real.log (Ωs (k + 1) l / Ωs k l)) := fun k =>
      ⟨mul_nonneg (hX j).le (klTerm_nonneg (div_pos (hΩpos (k + 1) j) (hΩpos k j))),
       Finset.single_le_sum (fun l _ => mul_nonneg (hX l).le (klTerm_nonneg (div_pos (hΩpos (k + 1) l) (hΩpos k l)))) (Finset.mem_univ j)⟩
    have hXkl : Tendsto (fun k => X j * ((Ωs (k + 1) j / Ωs k j - 1) - Real.log (Ωs (k + 1) j / Ωs k j))) atTop (𝓝 0) :=
      squeeze_zero (fun k => (hle k).1) (fun k => (hle k).2) hdiff
    have := hXkl.const_mul (X j)⁻¹
    simp only [mul_zero, inv_mul_cancel_left₀ (hX j).ne'] at this
    exact this
  -- Bounds on log(Φs k i * Ωs k j) for positive edges
  have hedge_log_bdd : ∀ i j, 0 < φ i j → ∃ M : ℝ, 0 ≤ M ∧ ∀ k, |Real.log (Φs k i * Ωs k j)| ≤ M := by
    intro i j hp
    have hBp := (hBpos i j).mpr hp
    set M0 := (D 0) / B i j
    have hM0 : 0 ≤ M0 := div_nonneg (hD_nn 0) hBp.le
    have hkt : ∀ k, ((φ i j * X i * X j / (Φs k i * Ωs k j)) / B i j - 1) -
        Real.log ((φ i j * X i * X j / (Φs k i * Ωs k j)) / B i j) ≤ M0 := by
      intro k
      have hDk : D k ≤ D 0 := hD_anti (Nat.zero_le k)
      have hterm := kl_div_eq_klTerm hB0 hBpos hBrow hφ hX (hΦpos k) (hΩpos k) (fun _ => rfl)
      have hsingle : B i j * (((φ i j * X i * X j / (Φs k i * Ωs k j)) / B i j - 1) -
          Real.log ((φ i j * X i * X j / (Φs k i * Ωs k j)) / B i j)) ≤ D k := by
        change _ ≤ ∑ a, ∑ b, _
        rw [hterm]
        have hnn_term : ∀ a b, 0 ≤ (if 0 < φ a b then B a b * (((φ a b * X a * X b / (Φs k a * Ωs k b)) / B a b - 1) -
            Real.log ((φ a b * X a * X b / (Φs k a * Ωs k b)) / B a b)) else 0) := by
          intro a b; split_ifs with hab
          · have hBab := (hBpos a b).mpr hab
            exact mul_nonneg hBab.le (klTerm_nonneg (div_pos (div_pos (mul_pos (mul_pos hab (hX a)) (hX b)) (mul_pos (hΦpos k a) (hΩpos k b))) hBab))
          · exact le_rfl
        have h1 : (if 0 < φ i j then B i j * (((φ i j * X i * X j / (Φs k i * Ωs k j)) / B i j - 1) -
            Real.log ((φ i j * X i * X j / (Φs k i * Ωs k j)) / B i j)) else 0) ≤
            ∑ b, if 0 < φ i b then B i b * (((φ i b * X i * X b / (Φs k i * Ωs k b)) / B i b - 1) -
            Real.log ((φ i b * X i * X b / (Φs k i * Ωs k b)) / B i b)) else 0 :=
          Finset.single_le_sum (fun b _ => hnn_term i b) (Finset.mem_univ j)
        have h2 : ∑ b, (if 0 < φ i b then B i b * (((φ i b * X i * X b / (Φs k i * Ωs k b)) / B i b - 1) -
            Real.log ((φ i b * X i * X b / (Φs k i * Ωs k b)) / B i b)) else 0) ≤
            ∑ a, ∑ b, if 0 < φ a b then B a b * (((φ a b * X a * X b / (Φs k a * Ωs k b)) / B a b - 1) -
            Real.log ((φ a b * X a * X b / (Φs k a * Ωs k b)) / B a b)) else 0 :=
          Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hnn_term a b) (Finset.mem_univ i)
        simp only [hp, if_true] at h1
        exact h1.trans h2
      have : B i j * (((φ i j * X i * X j / (Φs k i * Ωs k j)) / B i j - 1) -
          Real.log ((φ i j * X i * X j / (Φs k i * Ωs k j)) / B i j)) ≤ D 0 := hsingle.trans hDk
      exact (le_div_iff₀' hBp).mpr this
    have hlo_hi : ∀ k, Real.exp (-(M0 + 1)) ≤ (φ i j * X i * X j / (Φs k i * Ωs k j)) / B i j ∧
        (φ i j * X i * X j / (Φs k i * Ωs k j)) / B i j ≤ 2 * (M0 + 2) := fun k =>
      klTerm_bdd (div_pos (div_pos (mul_pos (mul_pos hp (hX i)) (hX j)) (mul_pos (hΦpos k i) (hΩpos k j))) hBp) hM0 (hkt k)
    set c := φ i j * X i * X j / B i j
    have hc : 0 < c := div_pos (mul_pos (mul_pos hp (hX i)) (hX j)) hBp
    refine ⟨|Real.log c| + |-(M0 + 1)| + |Real.log (2 * (M0 + 2))|, by positivity, fun k => ?_⟩
    have ht_eq : (φ i j * X i * X j / (Φs k i * Ωs k j)) / B i j = c / (Φs k i * Ωs k j) := by
      simp only [c]; ring
    have h1 := (hlo_hi k).1
    have h2 := (hlo_hi k).2
    rw [ht_eq] at h1 h2
    have hlog_lo : -(M0 + 1) ≤ Real.log (c / (Φs k i * Ωs k j)) := by
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have hlog_hi : Real.log (c / (Φs k i * Ωs k j)) ≤ Real.log (2 * (M0 + 2)) :=
      Real.log_le_log (div_pos hc (mul_pos (hΦpos k i) (hΩpos k j))) h2
    rw [Real.log_div hc.ne' (mul_pos (hΦpos k i) (hΩpos k j)).ne'] at hlog_lo hlog_hi
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log c), le_abs_self (Real.log c), le_abs_self (-(M0 + 1)), le_abs_self (Real.log (2 * (M0 + 2))), neg_abs_le (-(M0 + 1)), neg_abs_le (Real.log (2 * (M0 + 2)))]
  -- Signed log function on Sum (Fin n) (Fin n)
  let slog : ℕ → Fin n ⊕ Fin n → ℝ := fun k x => match x with
    | Sum.inl i => - Real.log (Φs k i)
    | Sum.inr j => Real.log (Ωs k j)
  have hrel_bdd : ∀ a b, R a b → ∃ M : ℝ, 0 ≤ M ∧ ∀ k, |slog k b - slog k a| ≤ M := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      cases x with
      | inl i =>
        cases y with
        | inl _ => simp [BipartiteRel] at hxy
        | inr j =>
          simp only [BipartiteRel] at hxy
          obtain ⟨M, hM, hMb⟩ := hedge_log_bdd i j hxy
          exact ⟨M, hM, fun k => by
            change |Real.log (Ωs k j) - (- Real.log (Φs k i))| ≤ M
            rw [sub_neg_eq_add, add_comm, ← Real.log_mul (hΦpos k i).ne' (hΩpos k j).ne']
            exact hMb k⟩
      | inr j =>
        cases y with
        | inr _ => simp [BipartiteRel] at hxy
        | inl i =>
          simp only [BipartiteRel] at hxy
          obtain ⟨M, hM, hMb⟩ := hedge_log_bdd i j hxy
          exact ⟨M, hM, fun k => by
            change |- Real.log (Φs k i) - Real.log (Ωs k j)| ≤ M
            have heq : - Real.log (Φs k i) - Real.log (Ωs k j) = - Real.log (Φs k i * Ωs k j) := by
              rw [Real.log_mul (hΦpos k i).ne' (hΩpos k j).ne']; ring
            rw [heq, abs_neg]; exact hMb k⟩
    | refl x => exact ⟨0, le_rfl, fun k => by simp⟩
    | symm x y _ ih =>
      obtain ⟨M, hM, hMb⟩ := ih
      exact ⟨M, hM, fun k => by rw [← abs_neg, neg_sub]; exact hMb k⟩
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨M1, hM1, h1⟩ := ih1
      obtain ⟨M2, hM2, h2⟩ := ih2
      exact ⟨M1 + M2, add_nonneg hM1 hM2, fun k => by
        calc |slog k z - slog k x| = |(slog k z - slog k y) + (slog k y - slog k x)| := by ring_nf
          _ ≤ |slog k z - slog k y| + |slog k y - slog k x| := abs_add_le _ _
          _ ≤ M2 + M1 := add_le_add (h2 k) (h1 k)
          _ = M1 + M2 := add_comm _ _⟩
  -- Per-component convergence of ∑_{j ∈ T} X j * log (Ωs k j)
  have hcomp_LΩ : ∀ j₀ : Fin n,
      let S := Finset.univ.filter (fun i => R (Sum.inl i) (Sum.inr j₀))
      let T := Finset.univ.filter (fun j => R (Sum.inr j) (Sum.inr j₀))
      ∃ L : ℝ, Tendsto (fun k => ∑ j ∈ T, X j * Real.log (Ωs k j)) atTop (𝓝 L) := by
    intro j₀ S T
    have hST : ∀ i j, 0 < φ i j → (i ∈ S ↔ j ∈ T) := fun i j hp => by
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel (Sum.inr j) (Sum.inl i) hp) h,
             fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel (Sum.inl i) (Sum.inr j) hp) h⟩
    have hΩT_anti : Antitone (fun k => ∑ j ∈ T, X j * Real.log (Ωs k j)) :=
      antitone_nat_of_succ_le fun k => by
        have h := hΩ_step_comp S T hST k
        have hnn : 0 ≤ ∑ j ∈ T, X j * ((Ωs (k + 1) j / Ωs k j - 1) - Real.log (Ωs (k + 1) j / Ωs k j)) :=
          Finset.sum_nonneg fun j _ => mul_nonneg (hX j).le (klTerm_nonneg (div_pos (hΩpos (k + 1) j) (hΩpos k j)))
        linarith
    have hΦS_anti : Antitone (fun k => ∑ i ∈ S, X i * Real.log (Φs k i)) :=
      antitone_nat_of_succ_le fun k => by
        have h := hΦ_step_comp S T hST k
        have hnn : 0 ≤ ∑ i ∈ S, X i * ((Φs (k + 1) i / Φs k i - 1) - Real.log (Φs (k + 1) i / Φs k i)) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hX i).le (klTerm_nonneg (div_pos (hΦpos (k + 1) i) (hΦpos k i)))
        linarith
    have hST_lb : ∃ K : ℝ, ∀ k, K ≤ (∑ i ∈ S, X i * Real.log (Φs k i)) + (∑ j ∈ T, X j * Real.log (Ωs k j)) := by
      have hS_ne : S.Nonempty := by
        obtain ⟨i₀, hi₀⟩ := exists_pos_row hX hB' j₀
        refine ⟨i₀, ?_⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Relation.EqvGen.rel (Sum.inl i₀) (Sum.inr j₀) hi₀
      have hdiff_bdd : ∀ i ∈ S, ∀ j ∈ T, ∃ M : ℝ, ∀ k, |Real.log (Φs k i) + Real.log (Ωs k j)| ≤ M := by
        intro i hi j hj
        have hRij : R (Sum.inl i) (Sum.inr j) := by
          simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          exact Relation.EqvGen.trans _ _ _ hi (Relation.EqvGen.symm _ _ hj)
        obtain ⟨M, _, hM⟩ := hrel_bdd _ _ hRij
        exact ⟨M, fun k => by
          have := hM k
          change |Real.log (Ωs k j) - (-Real.log (Φs k i))| ≤ M at this
          rw [sub_neg_eq_add, add_comm] at this; exact this⟩
      choose Mf hMf using fun i (hi : i ∈ S) j (hj : j ∈ T) => hdiff_bdd i hi j hj
      set K := - ∑ i ∈ S, ∑ j ∈ T, (X i * X j / (∑ l ∈ S, X l)) * (if hi : i ∈ S then if hj : j ∈ T then Mf i hi j hj else 0 else 0)
      have hXsum_pos : 0 < ∑ l ∈ S, X l := Finset.sum_pos (fun l _ => hX l) hS_ne
      refine ⟨K, fun k => ?_⟩
      have heq_sum : (∑ i ∈ S, X i * Real.log (Φs k i)) + (∑ j ∈ T, X j * Real.log (Ωs k j)) =
          ∑ i ∈ S, ∑ j ∈ T, (X i * X j / (∑ l ∈ S, X l)) * (Real.log (Φs k i) + Real.log (Ωs k j)) := by
        have hST_eq : ∑ l ∈ S, X l = ∑ l ∈ T, X l := hcomp_sum S T hST
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul]
          have : ∑ j ∈ T, X i * X j / (∑ l ∈ S, X l) = X i * (∑ j ∈ T, X j) / (∑ l ∈ S, X l) := by
            rw [Finset.mul_sum, Finset.sum_div]
          rw [this, ← hST_eq, mul_div_cancel_right₀ _ hXsum_pos.ne']
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul]
          have : ∑ i ∈ S, X i * X j / (∑ l ∈ S, X l) = (∑ i ∈ S, X i) * X j / (∑ l ∈ S, X l) := by
            rw [Finset.sum_mul, Finset.sum_div]
          rw [this, mul_div_cancel_left₀ _ hXsum_pos.ne']
      rw [heq_sum]
      simp only [K, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      rw [dif_pos hi, dif_pos hj]
      have hw : 0 ≤ X i * X j / (∑ l ∈ S, X l) := div_nonneg (mul_nonneg (hX i).le (hX j).le) hXsum_pos.le
      have hlb : -Mf i hi j hj ≤ Real.log (Φs k i) + Real.log (Ωs k j) := (abs_le.mp (hMf i hi j hj k)).1
      nlinarith
    obtain ⟨K, hK⟩ := hST_lb
    have hΩT_bdd : BddBelow (Set.range (fun k => ∑ j ∈ T, X j * Real.log (Ωs k j))) :=
      ⟨K - ∑ i ∈ S, X i * Real.log (Φs 0 i), by
        rintro _ ⟨k, rfl⟩; linarith [hK k, hΦS_anti (Nat.zero_le k)]⟩
    exact ⟨_, tendsto_atTop_ciInf hΩT_anti hΩT_bdd⟩
  -- Hence every log (Ωs k j) is bounded!
  choose Lcomp hLcomp using hcomp_LΩ
  have hlogΩ_bdd : ∀ j, ∃ M : ℝ, ∀ k, |Real.log (Ωs k j)| ≤ M := by
    intro j
    let T := Finset.univ.filter (fun l => R (Sum.inr l) (Sum.inr j))
    have hjT : j ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.EqvGen.refl _
    have hXsum_pos : 0 < ∑ l ∈ T, X l := Finset.sum_pos (fun l _ => hX l) ⟨j, hjT⟩
    have hdiff : ∀ l ∈ T, ∃ M : ℝ, ∀ k, |Real.log (Ωs k j) - Real.log (Ωs k l)| ≤ M := fun l hl => by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      obtain ⟨M, _, hM⟩ := hrel_bdd _ _ hl
      exact ⟨M, fun k => hM k⟩
    choose Md hMd using fun l (hl : l ∈ T) => hdiff l hl
    have hS_bdd : ∃ MS : ℝ, ∀ k, |∑ l ∈ T, X l * Real.log (Ωs k l)| ≤ MS := by
      have hconv := hLcomp j
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv) 1 one_pos
      refine ⟨max (|Lcomp j| + 1) (∑ k ∈ Finset.range N, |∑ l ∈ T, X l * Real.log (Ωs k l)|), fun k => ?_⟩
      by_cases hk : k < N
      · exact (Finset.single_le_sum (f := fun m => |∑ l ∈ T, X l * Real.log (Ωs m l)|)
            (fun m _ => abs_nonneg _) (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
      · have := hN k (not_lt.mp hk)
        rw [Real.dist_eq] at this
        have htri : |∑ l ∈ T, X l * Real.log (Ωs k l)| ≤ |Lcomp j| + 1 := by
          linarith [abs_sub_abs_le_abs_sub (∑ l ∈ T, X l * Real.log (Ωs k l)) (Lcomp j)]
        exact htri.trans (le_max_left _ _)
    obtain ⟨MS, hMS⟩ := hS_bdd
    set MD := ∑ l ∈ T, X l * (if hl : l ∈ T then Md l hl else 0)
    refine ⟨(MD + MS) / (∑ l ∈ T, X l), fun k => ?_⟩
    have hid : (∑ l ∈ T, X l) * Real.log (Ωs k j) =
        (∑ l ∈ T, X l * (Real.log (Ωs k j) - Real.log (Ωs k l))) + (∑ l ∈ T, X l * Real.log (Ωs k l)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    have h1 : |∑ l ∈ T, X l * (Real.log (Ωs k j) - Real.log (Ωs k l))| ≤ MD := by
      calc |∑ l ∈ T, X l * (Real.log (Ωs k j) - Real.log (Ωs k l))|
          ≤ ∑ l ∈ T, |X l * (Real.log (Ωs k j) - Real.log (Ωs k l))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ MD := Finset.sum_le_sum fun l hl => by
          rw [abs_mul, abs_of_pos (hX l), dif_pos hl]
          exact mul_le_mul_of_nonneg_left (hMd l hl k) (hX l).le
    have habs : (∑ l ∈ T, X l) * |Real.log (Ωs k j)| ≤ MD + MS := by
      calc (∑ l ∈ T, X l) * |Real.log (Ωs k j)|
          = |(∑ l ∈ T, X l) * Real.log (Ωs k j)| := by rw [abs_mul, abs_of_pos hXsum_pos]
        _ ≤ |∑ l ∈ T, X l * (Real.log (Ωs k j) - Real.log (Ωs k l))| + |∑ l ∈ T, X l * Real.log (Ωs k l)| := by
            rw [hid]; exact abs_add_le _ _
        _ ≤ MD + MS := add_le_add h1 (hMS k)
    exact (le_div_iff₀' hXsum_pos).mpr habs
  -- Compactness gives a convergent subsequence of log (Ωs k)
  choose MΩ hMΩ using hlogΩ_bdd
  have hcomp_set : IsCompact (Set.pi Set.univ fun j : Fin n => Set.Icc (-MΩ j) (MΩ j)) :=
    isCompact_univ_pi fun j => isCompact_Icc
  have hmem : ∀ k, (fun j => Real.log (Ωs k j)) ∈ Set.pi Set.univ fun j : Fin n => Set.Icc (-MΩ j) (MΩ j) :=
    fun k j _ => abs_le.mp (hMΩ j k)
  obtain ⟨u, _, σ, hσ_mono, hσ_lim⟩ := hcomp_set.tendsto_subseq hmem
  set Ωstar : Fin n → ℝ := fun j => Real.exp (u j)
  have hΩstar_pos : ∀ j, 0 < Ωstar j := fun j => Real.exp_pos (u j)
  have hΩ_sub : Tendsto (fun m => Ωs (σ m)) atTop (𝓝 Ωstar) := by
    rw [tendsto_pi_nhds] at hσ_lim ⊢
    intro j
    have := (Real.continuous_exp.tendsto (u j)).comp (hσ_lim j)
    exact this.congr fun m => Real.exp_log (hΩpos (σ m) j)
  set Φstar : Fin n → ℝ := rowUpdate φ X Ωstar
  have hΦstar_pos : ∀ i, 0 < Φstar i := fun i => rowUpdate_pos hφ hX hB' hΩstar_pos i
  have hrow_cont : ∀ (f : ℕ → Fin n → ℝ) (g : Fin n → ℝ), (∀ j, 0 < g j) →
      Tendsto f atTop (𝓝 g) → Tendsto (fun m => rowUpdate φ X (f m)) atTop (𝓝 (rowUpdate φ X g)) := by
    intro f g hg hfg
    rw [tendsto_pi_nhds] at hfg ⊢
    intro i; unfold rowUpdate
    exact tendsto_finsetSum _ fun l _ => tendsto_const_nhds.div (hfg l) (hg l).ne'
  have hcol_cont : ∀ (f : ℕ → Fin n → ℝ) (g : Fin n → ℝ), (∀ i, 0 < g i) →
      Tendsto f atTop (𝓝 g) → Tendsto (fun m => colUpdate φ X (f m)) atTop (𝓝 (colUpdate φ X g)) := by
    intro f g hg hfg
    rw [tendsto_pi_nhds] at hfg ⊢
    intro j; unfold colUpdate
    exact tendsto_finsetSum _ fun l _ => tendsto_const_nhds.div (hfg l) (hg l).ne'
  have hΦ_sub : Tendsto (fun m => Φs (σ m)) atTop (𝓝 Φstar) :=
    hrow_cont (fun m => Ωs (σ m)) Ωstar hΩstar_pos hΩ_sub
  have hΩ_sub_succ : Tendsto (fun m => Ωs (σ m + 1)) atTop (𝓝 Ωstar) := by
    rw [tendsto_pi_nhds] at hΩ_sub ⊢
    intro j
    have hr := (hΩ_ratio_tendsto j).comp hσ_mono.tendsto_atTop
    have := hr.mul (hΩ_sub j)
    simp only [one_mul] at this
    exact this.congr fun m => div_mul_cancel₀ _ (hΩpos (σ m) j).ne'
  have hcol_eq : ∀ j, Ωstar j = colUpdate φ X Φstar j := fun j =>
    tendsto_nhds_unique ((tendsto_pi_nhds.mp hΩ_sub_succ) j) ((tendsto_pi_nhds.mp (hcol_cont _ _ hΦstar_pos hΦ_sub)) j)
  have hsol : IsPosSolution φ X Φstar Ωstar := ⟨hΦstar_pos, hΩstar_pos, fun _ => rfl, hcol_eq⟩
  -- Now apply KL monotonicity with B* = P*!
  let Pstar : Matrix (Fin n) (Fin n) ℝ := fun i j => φ i j * X i * X j / (Φstar i * Ωstar j)
  have hP0 : ∀ i j, 0 ≤ Pstar i j := fun i j =>
    div_nonneg (mul_nonneg (mul_nonneg (hφ i j) (hX i).le) (hX j).le) (mul_pos (hΦstar_pos i) (hΩstar_pos j)).le
  have hPpos : ∀ i j, 0 < Pstar i j ↔ 0 < φ i j := fun i j => by
    simp only [Pstar]
    have hd : 0 < Φstar i * Ωstar j := mul_pos (hΦstar_pos i) (hΩstar_pos j)
    constructor
    · intro h; by_contra hle; have hz : φ i j = 0 := le_antisymm (not_lt.mp hle) (hφ i j); simp [hz] at h
    · intro h; exact div_pos (mul_pos (mul_pos h (hX i)) (hX j)) hd
  have hProw : ∀ i, ∑ j, Pstar i j = X i := fun i => by
    simp only [Pstar]; rw [← step_row_sum_eq hΦstar_pos hΩstar_pos hX i]
    have := hsol.2.2.1 i; unfold rowUpdate; rw [← this, div_self (hΦstar_pos i).ne', mul_one]
  have hPcol : ∀ j, ∑ i, Pstar i j = X j := fun j => by
    simp only [Pstar]; rw [← step_col_sum_eq hΦstar_pos hΩstar_pos hX j]
    have := hsol.2.2.2 j; unfold colUpdate; rw [← this, div_self (hΩstar_pos j).ne', mul_one]
  let DP : ℕ → ℝ := fun k =>
    ∑ i, ∑ j, if 0 < φ i j then Pstar i j * Real.log (Pstar i j * Φs k i * Ωs k j / (φ i j * X i * X j)) else 0
  have hDP_eq : ∀ k, DP k =
      (∑ i, ∑ j, if 0 < φ i j then Pstar i j * Real.log (Pstar i j / (φ i j * X i * X j)) else 0) +
      (∑ i, X i * Real.log (Φs k i)) + (∑ j, X j * Real.log (Ωs k j)) :=
    fun k => kl_div_eq hP0 hPpos hProw hPcol (hΦpos k) (hΩpos k) hX
  have hDP_anti : Antitone DP := fun a b hab => by
    rw [hDP_eq a, hDP_eq b]; linarith [hΦ_anti hab, hΩ_anti hab]
  have hDP_nn : ∀ k, 0 ≤ DP k := fun k =>
    kl_div_nonneg hP0 hPpos hProw hφ hX (hΦpos k) (hΩpos k) (fun _ => rfl)
  have hDP_sub : Tendsto (fun m => DP (σ m)) atTop (𝓝 0) := by
    have : Tendsto (fun m => DP (σ m)) atTop (𝓝 (∑ i, ∑ j, if 0 < φ i j then
        Pstar i j * Real.log (Pstar i j * Φstar i * Ωstar j / (φ i j * X i * X j)) else 0)) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      split_ifs with hp
      · refine tendsto_const_nhds.mul ?_
        have hnum : Tendsto (fun m => Pstar i j * Φs (σ m) i * Ωs (σ m) j / (φ i j * X i * X j)) atTop
            (𝓝 (Pstar i j * Φstar i * Ωstar j / (φ i j * X i * X j))) :=
          ((tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hΦ_sub) i)).mul ((tendsto_pi_nhds.mp hΩ_sub) j)).div_const _
        have hpos_lim : Pstar i j * Φstar i * Ωstar j / (φ i j * X i * X j) ≠ 0 := by
          simp only [Pstar]; field_simp [hp.ne', (hX i).ne', (hX j).ne', (hΦstar_pos i).ne', (hΩstar_pos j).ne']; exact one_ne_zero
        exact (Real.continuousAt_log hpos_lim).tendsto.comp hnum
      · exact tendsto_const_nhds
    have hzero : (∑ i, ∑ j, if 0 < φ i j then
        Pstar i j * Real.log (Pstar i j * Φstar i * Ωstar j / (φ i j * X i * X j)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hp
      · have : Pstar i j * Φstar i * Ωstar j / (φ i j * X i * X j) = 1 := by
          simp only [Pstar]; field_simp [hp.ne', (hX i).ne', (hX j).ne', (hΦstar_pos i).ne', (hΩstar_pos j).ne']
        rw [this, Real.log_one, mul_zero]
      · rfl
    rwa [hzero] at this
  have hDP_zero : Tendsto DP atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hDP_sub ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := hDP_sub ε hε
    refine ⟨σ M, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hDP_nn k)]
    have h1 := hDP_anti hk
    have h2 := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hDP_nn (σ M))] at h2
    linarith
  -- Hence for every positive edge, Φs k i * Ωs k j → Φstar i * Ωstar j
  have hprod_tendsto : ∀ i j, 0 < φ i j →
      Tendsto (fun k => Φs k i * Ωs k j) atTop (𝓝 (Φstar i * Ωstar j)) := by
    intro i j hp
    have hPp := (hPpos i j).mpr hp
    have hkl : Tendsto (fun k => ((Φstar i * Ωstar j) / (Φs k i * Ωs k j) - 1) -
        Real.log ((Φstar i * Ωstar j) / (Φs k i * Ωs k j))) atTop (𝓝 0) := by
      have hterm_le : ∀ k, 0 ≤ Pstar i j * (((Φstar i * Ωstar j) / (Φs k i * Ωs k j) - 1) -
            Real.log ((Φstar i * Ωstar j) / (Φs k i * Ωs k j))) ∧
          Pstar i j * (((Φstar i * Ωstar j) / (Φs k i * Ωs k j) - 1) -
            Real.log ((Φstar i * Ωstar j) / (Φs k i * Ωs k j))) ≤ DP k := by
        intro k
        have hpos_r := div_pos (mul_pos (hΦstar_pos i) (hΩstar_pos j)) (mul_pos (hΦpos k i) (hΩpos k j))
        refine ⟨mul_nonneg hPp.le (klTerm_nonneg hpos_r), ?_⟩
        change _ ≤ ∑ a, ∑ b, _
        rw [kl_div_eq_klTerm hP0 hPpos hProw hφ hX (hΦpos k) (hΩpos k) (fun _ => rfl)]
        have hsimp : (φ i j * X i * X j / (Φs k i * Ωs k j)) / Pstar i j =
            (Φstar i * Ωstar j) / (Φs k i * Ωs k j) := by
          simp only [Pstar]; field_simp [hp.ne', (hX i).ne', (hX j).ne', (hΦstar_pos i).ne', (hΩstar_pos j).ne', (hΦpos k i).ne', (hΩpos k j).ne']
        have hnn : ∀ a b, 0 ≤ (if 0 < φ a b then Pstar a b * (((φ a b * X a * X b / (Φs k a * Ωs k b)) / Pstar a b - 1) -
            Real.log ((φ a b * X a * X b / (Φs k a * Ωs k b)) / Pstar a b)) else 0) := by
          intro a b; split_ifs with hab
          · have hPab := (hPpos a b).mpr hab
            exact mul_nonneg hPab.le (klTerm_nonneg (div_pos (div_pos (mul_pos (mul_pos hab (hX a)) (hX b)) (mul_pos (hΦpos k a) (hΩpos k b))) hPab))
          · exact le_rfl
        have h1 : (if 0 < φ i j then Pstar i j * (((φ i j * X i * X j / (Φs k i * Ωs k j)) / Pstar i j - 1) -
            Real.log ((φ i j * X i * X j / (Φs k i * Ωs k j)) / Pstar i j)) else 0) ≤
            ∑ b, if 0 < φ i b then Pstar i b * (((φ i b * X i * X b / (Φs k i * Ωs k b)) / Pstar i b - 1) -
            Real.log ((φ i b * X i * X b / (Φs k i * Ωs k b)) / Pstar i b)) else 0 :=
          Finset.single_le_sum (fun b _ => hnn i b) (Finset.mem_univ j)
        have h2 : ∑ b, (if 0 < φ i b then Pstar i b * (((φ i b * X i * X b / (Φs k i * Ωs k b)) / Pstar i b - 1) -
            Real.log ((φ i b * X i * X b / (Φs k i * Ωs k b)) / Pstar i b)) else 0) ≤
            ∑ a, ∑ b, if 0 < φ a b then Pstar a b * (((φ a b * X a * X b / (Φs k a * Ωs k b)) / Pstar a b - 1) -
            Real.log ((φ a b * X a * X b / (Φs k a * Ωs k b)) / Pstar a b)) else 0 :=
          Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) (Finset.mem_univ i)
        simp only [hp, if_true, hsimp] at h1
        exact h1.trans h2
      have hPkl := squeeze_zero (fun k => (hterm_le k).1) (fun k => (hterm_le k).2) hDP_zero
      have := hPkl.const_mul (Pstar i j)⁻¹
      simp only [mul_zero, inv_mul_cancel_left₀ hPp.ne'] at this
      exact this
    have hr := tendsto_one_of_klTerm_tendsto_zero
      (fun k => div_pos (mul_pos (hΦstar_pos i) (hΩstar_pos j)) (mul_pos (hΦpos k i) (hΩpos k j))) hkl
    have hinv := hr.inv₀ one_ne_zero
    simp only [inv_one, inv_div] at hinv
    have := hinv.mul tendsto_const_nhds (b := Φstar i * Ωstar j)
    simp only [one_mul] at this
    exact this.congr fun k => div_mul_cancel₀ _ (mul_pos (hΦstar_pos i) (hΩstar_pos j)).ne'
  -- Transfer convergence along R to every Ωs k j!
  let sstar : Fin n ⊕ Fin n → ℝ := fun x => match x with
    | Sum.inl i => - Real.log (Φstar i)
    | Sum.inr j => Real.log (Ωstar j)
  have hrel_tendsto : ∀ a b, R a b → Tendsto (fun k => slog k b - slog k a) atTop (𝓝 (sstar b - sstar a)) := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      cases x with
      | inl i =>
        cases y with
        | inl _ => simp [BipartiteRel] at hxy
        | inr j =>
          simp only [BipartiteRel] at hxy
          have hlog := (Real.continuousAt_log (mul_pos (hΦstar_pos i) (hΩstar_pos j)).ne').tendsto.comp (hprod_tendsto i j hxy)
          have h1 : sstar (Sum.inr j) - sstar (Sum.inl i) = Real.log (Φstar i * Ωstar j) := by
            simp only [sstar, sub_neg_eq_add, add_comm, Real.log_mul (hΦstar_pos i).ne' (hΩstar_pos j).ne']
          rw [h1]
          exact hlog.congr fun k => by
            change Real.log (Φs k i * Ωs k j) = Real.log (Ωs k j) - (-Real.log (Φs k i))
            rw [Real.log_mul (hΦpos k i).ne' (hΩpos k j).ne']; ring
      | inr j =>
        cases y with
        | inr _ => simp [BipartiteRel] at hxy
        | inl i =>
          simp only [BipartiteRel] at hxy
          have hlog := ((Real.continuousAt_log (mul_pos (hΦstar_pos i) (hΩstar_pos j)).ne').tendsto.comp (hprod_tendsto i j hxy)).neg
          have h1 : sstar (Sum.inl i) - sstar (Sum.inr j) = -Real.log (Φstar i * Ωstar j) := by
            simp only [sstar, Real.log_mul (hΦstar_pos i).ne' (hΩstar_pos j).ne']; ring
          rw [h1]
          exact hlog.congr fun k => by
            change -Real.log (Φs k i * Ωs k j) = -Real.log (Φs k i) - Real.log (Ωs k j)
            rw [Real.log_mul (hΦpos k i).ne' (hΩpos k j).ne']; ring
    | refl x => simp only [sub_self]; exact tendsto_const_nhds
    | symm x y _ ih =>
      have := ih.neg
      have heq : -(sstar y - sstar x) = sstar x - sstar y := by ring
      rw [heq] at this
      exact this.congr fun k => by ring
    | trans x y z _ _ ih1 ih2 =>
      have := ih2.add ih1
      have heq : sstar z - sstar y + (sstar y - sstar x) = sstar z - sstar x := by ring
      rw [heq] at this
      exact this.congr fun k => by ring
  have hΩ_tendsto : Tendsto Ωs atTop (𝓝 Ωstar) := by
    rw [tendsto_pi_nhds]
    intro j
    let T := Finset.univ.filter (fun l => R (Sum.inr l) (Sum.inr j))
    have hjT : j ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.EqvGen.refl _
    have hXsum_pos : 0 < ∑ l ∈ T, X l := Finset.sum_pos (fun l _ => hX l) ⟨j, hjT⟩
    have hL_eq : Lcomp j = ∑ l ∈ T, X l * Real.log (Ωstar l) := by
      have h1 := (hLcomp j).comp hσ_mono.tendsto_atTop
      have h2 : Tendsto (fun m => ∑ l ∈ T, X l * Real.log (Ωs (σ m) l)) atTop (𝓝 (∑ l ∈ T, X l * Real.log (Ωstar l))) :=
        tendsto_finsetSum _ fun l _ => tendsto_const_nhds.mul ((Real.continuousAt_log (hΩstar_pos l).ne').tendsto.comp ((tendsto_pi_nhds.mp hΩ_sub) l))
      exact tendsto_nhds_unique h1 h2
    have hdiff_sum : Tendsto (fun k => ∑ l ∈ T, X l * (Real.log (Ωs k j) - Real.log (Ωs k l))) atTop
        (𝓝 (∑ l ∈ T, X l * (Real.log (Ωstar j) - Real.log (Ωstar l)))) :=
      tendsto_finsetSum _ fun l hl => tendsto_const_nhds.mul (hrel_tendsto _ _ (Finset.mem_filter.mp hl).2)
    have hsum_t : Tendsto (fun k => (∑ l ∈ T, X l) * Real.log (Ωs k j)) atTop
        (𝓝 ((∑ l ∈ T, X l) * Real.log (Ωstar j))) := by
      have hadd := hdiff_sum.add (hLcomp j)
      rw [hL_eq] at hadd
      have htgt : (∑ l ∈ T, X l * (Real.log (Ωstar j) - Real.log (Ωstar l))) + (∑ l ∈ T, X l * Real.log (Ωstar l)) =
          (∑ l ∈ T, X l) * Real.log (Ωstar j) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      rw [htgt] at hadd
      exact hadd.congr fun k => by simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    have hlogj : Tendsto (fun k => Real.log (Ωs k j)) atTop (𝓝 (Real.log (Ωstar j))) := by
      have := hsum_t.const_mul (∑ l ∈ T, X l)⁻¹
      simp only [inv_mul_cancel_left₀ hXsum_pos.ne'] at this
      exact this
    have hexp := (Real.continuous_exp.tendsto _).comp hlogj
    rw [Real.exp_log (hΩstar_pos j)] at hexp
    exact hexp.congr fun k => Real.exp_log (hΩpos k j)
  exact ⟨Φstar, Ωstar, hsol, hrow_cont Ωs Ωstar hΩstar_pos hΩ_tendsto, hΩ_tendsto⟩

private lemma part_three {n : ℕ} {φ : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → ℝ}
    (hφ : ∀ i j, 0 ≤ φ i j) (hX : ∀ i, 0 < X i)
    (Φ Ω : Fin n → ℝ) (hsol : IsPosSolution φ X Φ Ω)
    (Φ' Ω' : Fin n → ℝ) (hΦ' : ∀ i, 0 < Φ' i) (hΩ' : ∀ j, 0 < Ω' j) :
    IsPosSolution φ X Φ' Ω' ↔ ∀ i j, 0 < φ i j → Φ' i * Ω' j = Φ i * Ω j := by
  obtain ⟨hΦ, hΩ, hrow, hcol⟩ := hsol
  constructor
  · rintro ⟨_, _, hrow', hcol'⟩
    let B : Matrix (Fin n) (Fin n) ℝ := fun i j => φ i j * X i * X j / (Φ i * Ω j)
    let B' : Matrix (Fin n) (Fin n) ℝ := fun i j => φ i j * X i * X j / (Φ' i * Ω' j)
    have hBrow : ∀ i, ∑ j, B i j = X i := fun i => by
      simp only [B]; rw [← step_row_sum_eq hΦ hΩ hX i]
      have := hrow i; unfold rowUpdate; rw [← this, div_self (hΦ i).ne', mul_one]
    have hBcol : ∀ j, ∑ i, B i j = X j := fun j => by
      simp only [B]; rw [← step_col_sum_eq hΦ hΩ hX j]
      have := hcol j; unfold colUpdate; rw [← this, div_self (hΩ j).ne', mul_one]
    have hB'row : ∀ i, ∑ j, B' i j = X i := fun i => by
      simp only [B']; rw [← step_row_sum_eq hΦ' hΩ' hX i]
      have := hrow' i; unfold rowUpdate; rw [← this, div_self (hΦ' i).ne', mul_one]
    have hB'col : ∀ j, ∑ i, B' i j = X j := fun j => by
      simp only [B']; rw [← step_col_sum_eq hΦ' hΩ' hX j]
      have := hcol' j; unfold colUpdate; rw [← this, div_self (hΩ' j).ne', mul_one]
    have hsum_zero : ∑ i, ∑ j, (B' i j - B i j) *
        (Real.log (Φ i / Φ' i) + Real.log (Ω j / Ω' j)) = 0 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ i, ∑ j, (B' i j - B i j) * Real.log (Φ i / Φ' i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_mul, Finset.sum_sub_distrib, hB'row i, hBrow i, sub_self, zero_mul]
      have h2 : ∑ i, ∑ j, (B' i j - B i j) * Real.log (Ω j / Ω' j) = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, Finset.sum_sub_distrib, hB'col j, hBcol j, sub_self, zero_mul]
      rw [h1, h2, add_zero]
    have hterm_eq : ∀ i j,
        (B' i j - B i j) * (Real.log (Φ i / Φ' i) + Real.log (Ω j / Ω' j)) =
        if 0 < φ i j then (B' i j - B i j) * (Real.log (B' i j) - Real.log (B i j)) else 0 := by
      intro i j
      split_ifs with hp
      · congr 1
        have hBp : 0 < B i j := div_pos (mul_pos (mul_pos hp (hX i)) (hX j)) (mul_pos (hΦ i) (hΩ j))
        have hB'p : 0 < B' i j := div_pos (mul_pos (mul_pos hp (hX i)) (hX j)) (mul_pos (hΦ' i) (hΩ' j))
        rw [← Real.log_mul (div_ne_zero (hΦ i).ne' (hΦ' i).ne') (div_ne_zero (hΩ j).ne' (hΩ' j).ne'),
            ← Real.log_div hB'p.ne' hBp.ne']
        congr 1
        simp only [B, B']
        field_simp [hp.ne', (hX i).ne', (hX j).ne', (hΦ i).ne', (hΩ j).ne', (hΦ' i).ne', (hΩ' j).ne']
      · have hz : φ i j = 0 := le_antisymm (not_lt.mp hp) (hφ i j)
        simp [B, B', hz]
    simp_rw [hterm_eq] at hsum_zero
    have hterm_nn : ∀ i j, 0 ≤ (if 0 < φ i j then (B' i j - B i j) * (Real.log (B' i j) - Real.log (B i j)) else 0) := by
      intro i j; split_ifs with hp
      · have hBp : 0 < B i j := div_pos (mul_pos (mul_pos hp (hX i)) (hX j)) (mul_pos (hΦ i) (hΩ j))
        have hB'p : 0 < B' i j := div_pos (mul_pos (mul_pos hp (hX i)) (hX j)) (mul_pos (hΦ' i) (hΩ' j))
        rcases le_total (B i j) (B' i j) with hle | hle
        · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.log_le_log hBp hle))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (Real.log_le_log hB'p hle))
      · exact le_rfl
    intro i j hp
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => hterm_nn a b).mp hsum_zero i (Finset.mem_univ i)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hterm_nn i b).mp hi0 j (Finset.mem_univ j)
    simp only [hp, if_true] at hj0
    have hBp : 0 < B i j := div_pos (mul_pos (mul_pos hp (hX i)) (hX j)) (mul_pos (hΦ i) (hΩ j))
    have hB'p : 0 < B' i j := div_pos (mul_pos (mul_pos hp (hX i)) (hX j)) (mul_pos (hΦ' i) (hΩ' j))
    have hBeq : B' i j = B i j := by
      rcases lt_trichotomy (B' i j) (B i j) with hlt | heq | hgt
      · have : Real.log (B' i j) < Real.log (B i j) := Real.log_lt_log hB'p hlt
        nlinarith
      · exact heq
      · have : Real.log (B i j) < Real.log (B' i j) := Real.log_lt_log hBp hgt
        nlinarith
    simp only [B, B'] at hBeq
    have hd1 : Φ i * Ω j ≠ 0 := mul_ne_zero (hΦ i).ne' (hΩ j).ne'
    have hd2 : Φ' i * Ω' j ≠ 0 := mul_ne_zero (hΦ' i).ne' (hΩ' j).ne'
    have hBeq' : X i * X j * (Φ i * Ω j) = X i * X j * (Φ' i * Ω' j) := by
      have h1 : φ i j * X i * X j / (Φ' i * Ω' j) = φ i j * X i * X j / (Φ i * Ω j) := hBeq
      have h2 := (div_eq_div_iff hd2 hd1).mp h1
      exact mul_left_cancel₀ hp.ne' (by linear_combination h2)
    exact (mul_left_cancel₀ (mul_ne_zero (hX i).ne' (hX j).ne') hBeq').symm
  · intro hprod
    refine ⟨hΦ', hΩ', fun i => ?_, fun j => ?_⟩
    · have : ∀ l, φ i l * X l / Ω' l = (Φ' i / Φ i) * (φ i l * X l / Ω l) := by
        intro l
        rcases eq_or_lt_of_le (hφ i l) with hz | hp
        · simp [← hz]
        · have heq := hprod i l hp
          calc φ i l * X l / Ω' l
              = φ i l * X l * (Φ' i * Ω' l) / (Ω' l * (Φ i * Ω l)) := by
                  rw [heq]; field_simp [(hΩ l).ne', (hΩ' l).ne', (hΦ i).ne']
            _ = (Φ' i / Φ i) * (φ i l * X l / Ω l) := by
                  field_simp [(hΩ l).ne', (hΩ' l).ne', (hΦ i).ne']
      simp_rw [this, ← Finset.mul_sum, ← hrow i, div_mul_cancel₀ _ (hΦ i).ne']
    · have : ∀ l, φ l j * X l / Φ' l = (Ω' j / Ω j) * (φ l j * X l / Φ l) := by
        intro l
        rcases eq_or_lt_of_le (hφ l j) with hz | hp
        · simp [← hz]
        · have heq := hprod l j hp
          calc φ l j * X l / Φ' l
              = φ l j * X l * (Φ' l * Ω' j) / (Φ' l * (Φ l * Ω j)) := by
                  rw [heq]; field_simp [(hΦ l).ne', (hΦ' l).ne', (hΩ j).ne']
            _ = (Ω' j / Ω j) * (φ l j * X l / Φ l) := by
                  field_simp [(hΦ l).ne', (hΦ' l).ne', (hΩ j).ne']
      simp_rw [this, ← Finset.mul_sum, ← hcol j, div_mul_cancel₀ _ (hΩ j).ne']

end OMA.P_mo_134188_c2

theorem OMA.solution : type_of% @OMA.S_mo_134188_c2.main := by
  intro n φ X hφ hX
  have h1_fwd : (∃ Φ Ω, OMA.S_mo_134188_c2.IsPosSolution φ X Φ Ω) → OMA.P_mo_134188_c2.HasSupport φ X := by
    rintro ⟨Φ, Ω, hΦ, hΩ, hrow, hcol⟩
    refine ⟨fun i j => φ i j * X i * X j / (Φ i * Ω j),
      fun i j => div_nonneg (mul_nonneg (mul_nonneg (hφ i j) (hX i).le) (hX j).le) (mul_pos (hΦ i) (hΩ j)).le,
      fun i j => ⟨fun h => by by_contra hle; simp [le_antisymm (not_lt.mp hle) (hφ i j)] at h,
                  fun h => div_pos (mul_pos (mul_pos h (hX i)) (hX j)) (mul_pos (hΦ i) (hΩ j))⟩,
      fun i => by rw [← OMA.P_mo_134188_c2.step_row_sum_eq hΦ hΩ hX i]; unfold OMA.S_mo_134188_c2.rowUpdate; rw [← hrow i, div_self (hΦ i).ne', mul_one],
      fun j => by rw [← OMA.P_mo_134188_c2.step_col_sum_eq hΦ hΩ hX j]; unfold OMA.S_mo_134188_c2.colUpdate; rw [← hcol j, div_self (hΩ j).ne', mul_one]⟩
  have h1_bwd : OMA.P_mo_134188_c2.HasSupport φ X → ∃ Φ Ω, OMA.S_mo_134188_c2.IsPosSolution φ X Φ Ω := fun hB => by
    obtain ⟨Φ, Ω, hsol, _, _⟩ := OMA.P_mo_134188_c2.part_two hφ hX hB (fun _ => 1) (fun _ => one_pos)
    exact ⟨Φ, Ω, hsol⟩
  refine ⟨⟨h1_fwd, h1_bwd⟩,
    fun hex Ω₀ hΩ₀ => OMA.P_mo_134188_c2.part_two hφ hX (h1_fwd hex) Ω₀ hΩ₀,
    fun Φ Ω hsol Φ' Ω' hΦ' hΩ' => OMA.P_mo_134188_c2.part_three hφ hX Φ Ω hsol Φ' Ω' hΦ' hΩ',
    fun hφpos => ?_⟩
  have hex : ∃ Φ Ω, OMA.S_mo_134188_c2.IsPosSolution φ X Φ Ω := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨fun i => i.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
    · set S := ∑ k : Fin n, X k
      have hS : 0 < S := Finset.sum_pos (fun k _ => hX k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      exact h1_bwd ⟨fun i j => X i * X j / S,
        fun i j => div_nonneg (mul_nonneg (hX i).le (hX j).le) hS.le,
        fun i j => ⟨fun _ => hφpos i j, fun _ => div_pos (mul_pos (hX i) (hX j)) hS⟩,
        fun i => by rw [← Finset.sum_div, ← Finset.mul_sum]; exact mul_div_cancel_right₀ _ hS.ne',
        fun j => by rw [← Finset.sum_div, ← Finset.sum_mul]; exact mul_div_cancel_left₀ _ hS.ne'⟩
  refine ⟨hex, fun Φ Ω hsol Φ' Ω' => ?_⟩
  constructor
  · intro hsol'
    have hprod := (OMA.P_mo_134188_c2.part_three hφ hX Φ Ω hsol Φ' Ω' hsol'.1 hsol'.2.1).mp hsol'
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨1, one_pos, funext fun i => i.elim0, funext fun j => j.elim0⟩
    · let i0 : Fin n := ⟨0, hn⟩
      let t := Ω' i0 / Ω i0
      have ht : 0 < t := div_pos (hsol'.2.1 i0) (hsol.2.1 i0)
      refine ⟨t, ht, funext fun i => ?_, funext fun j => ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, t]
        have heq := hprod i i0 (hφpos i i0)
        field_simp [(hsol'.2.1 i0).ne', (hsol.2.1 i0).ne']
        linarith
      · simp only [Pi.smul_apply, smul_eq_mul, t]
        have h1 := hprod i0 j (hφpos i0 j)
        have h2 := hprod i0 i0 (hφpos i0 i0)
        have : Φ' i0 * (Ω' j * Ω i0) = Φ' i0 * (Ω' i0 * Ω j) := by
          calc Φ' i0 * (Ω' j * Ω i0) = (Φ' i0 * Ω' j) * Ω i0 := by ring
            _ = (Φ i0 * Ω j) * Ω i0 := by rw [h1]
            _ = (Φ i0 * Ω i0) * Ω j := by ring
            _ = (Φ' i0 * Ω' i0) * Ω j := by rw [h2]
            _ = Φ' i0 * (Ω' i0 * Ω j) := by ring
        have heq := mul_left_cancel₀ (hsol'.1 i0).ne' this
        field_simp [(hsol.2.1 i0).ne']
        linarith
  · rintro ⟨t, ht, rfl, rfl⟩
    refine (OMA.P_mo_134188_c2.part_three hφ hX Φ Ω hsol (t⁻¹ • Φ) (t • Ω)
      (fun i => mul_pos (inv_pos.mpr ht) (hsol.1 i))
      (fun j => mul_pos ht (hsol.2.1 j))).mpr fun i j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [ht.ne']
