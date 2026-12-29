import OMAStatements.S_mo_363686_c2

namespace OMA.P_mo_363686_c2

private lemma choose_eq_sum_zero (t m : ℕ) :
    t.choose (m + 1) = ∑ p ∈ Finset.range t, p.choose m := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.choose_succ_succ, ih, Finset.sum_range_succ, add_comm]

private lemma choose_eq_sum_one (t m : ℕ) :
    t.choose (m + 2) = ∑ p ∈ Finset.range t, p.choose m * (t - 1 - p) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, mul_zero, add_zero]
    have hsum : ∑ p ∈ Finset.range t, p.choose m * (t - p) =
        (∑ p ∈ Finset.range t, p.choose m * (t - 1 - p)) +
        ∑ p ∈ Finset.range t, p.choose m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpt : p < t := Finset.mem_range.mp hp
      have heq : t - p = t - 1 - p + 1 := by omega
      rw [heq, mul_add, mul_one]
    rw [hsum, ← ih, ← choose_eq_sum_zero, Nat.choose_succ_succ, add_comm]

private lemma choose_eq_sum_two (t m : ℕ) :
    t.choose (m + 3) = ∑ p ∈ Finset.range t, p.choose m * (t - 1 - p).choose 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
    have hsum : ∑ p ∈ Finset.range t, p.choose m * (t - p).choose 2 =
        (∑ p ∈ Finset.range t, p.choose m * (t - 1 - p).choose 2) +
        ∑ p ∈ Finset.range t, p.choose m * (t - 1 - p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpt : p < t := Finset.mem_range.mp hp
      have heq : t - p = t - 1 - p + 1 := by omega
      rw [heq, Nat.choose_succ_succ, Nat.choose_one_right, mul_add, add_comm]
    rw [hsum, ← ih, ← choose_eq_sum_one, Nat.choose_succ_succ, add_comm]

private lemma choose_eq_sum_two_of_le {t N m : ℕ} (ht : t ≤ N) :
    t.choose (m + 3) = ∑ p ∈ Finset.range N, p.choose m * (t - 1 - p).choose 2 := by
  rw [choose_eq_sum_two]
  refine Finset.sum_subset (Finset.range_mono ht) fun p _ hp => ?_
  have htp : t ≤ p := by simpa [Finset.mem_range] using hp
  have h0 : t - 1 - p = 0 := by omega
  simp [h0]

private def ψ (u : ℤ) : ℤ :=
  if 1 ≤ u then u * (u - 1) else 0

private lemma ψ_nonneg (u : ℤ) : 0 ≤ ψ u := by
  unfold ψ
  split_ifs with h
  · exact mul_nonneg (by omega) (by omega)
  · rfl

private lemma ψ_eq_zero_of_le_one {u : ℤ} (hu : u ≤ 1) : ψ u = 0 := by
  unfold ψ
  split_ifs with h
  · have : u = 1 := by omega
    rw [this]; norm_num
  · rfl

private lemma two_mul_choose_two_eq_ψ (t p : ℕ) :
    2 * ((t - 1 - p).choose 2 : ℤ) = ψ ((t : ℤ) - (p + 1 : ℤ)) := by
  have hnat : 2 * (t - 1 - p).choose 2 = (t - 1 - p) * (t - 1 - p - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (t - 1 - p)).two_dvd
  have hint : 2 * ((t - 1 - p).choose 2 : ℤ) = ((t - 1 - p : ℕ) : ℤ) * (((t - 1 - p : ℕ) : ℤ) - 1) := by
    by_cases h : 1 ≤ t - 1 - p
    · have := congrArg (Nat.cast (R := ℤ)) hnat
      push_cast [Nat.cast_sub h] at this
      exact this
    · have h0 : t - 1 - p = 0 := by omega
      simp [h0]
  rw [hint]
  unfold ψ
  split_ifs with h
  · have hcast : ((t - 1 - p : ℕ) : ℤ) = (t : ℤ) - (p + 1 : ℤ) := by omega
    rw [hcast]
  · have h0 : t - 1 - p = 0 ∨ t - 1 - p = 1 := by omega
    rcases h0 with h0 | h0 <;> simp [h0]

private lemma g_nonneg {x₁ x₂ x₃ y₂ y₃ z : ℤ}
    (hx1 : 0 < x₁) (hx12 : x₁ ≤ x₂) (hxy : x₂ < y₂) (hy23 : y₂ ≤ y₃) (hyx : y₃ < x₃)
    (hs1 : x₁ + x₂ + x₃ = y₂ + y₃)
    (hs2 : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = y₂ ^ 2 + y₃ ^ 2)
    (hz : 1 ≤ z) :
    0 ≤ ψ (x₃ - z) + ψ (x₂ - z) + ψ (x₁ - z) - ψ (y₃ - z) - ψ (y₂ - z) := by
  have hall : ∀ w : ℤ,
      (x₃ - w) * (x₃ - w - 1) + (x₂ - w) * (x₂ - w - 1) + (x₁ - w) * (x₁ - w - 1)
        - (y₃ - w) * (y₃ - w - 1) - (y₂ - w) * (y₂ - w - 1) = w ^ 2 + w := fun w => by
    linear_combination hs2 - (2 * w + 1) * hs1
  by_cases h1 : x₃ - z ≤ 1
  · rw [ψ_eq_zero_of_le_one h1, ψ_eq_zero_of_le_one (by omega),
      ψ_eq_zero_of_le_one (by omega), ψ_eq_zero_of_le_one (by omega),
      ψ_eq_zero_of_le_one (by omega)]
    norm_num
  · by_cases h2 : y₃ - z ≤ 1
    · have hy3z : ψ (y₃ - z) = 0 := ψ_eq_zero_of_le_one h2
      have hy2z : ψ (y₂ - z) = 0 := ψ_eq_zero_of_le_one (by omega)
      rw [hy3z, hy2z]
      linarith [ψ_nonneg (x₃ - z), ψ_nonneg (x₂ - z), ψ_nonneg (x₁ - z)]
    · by_cases h3 : y₂ - z ≤ 1
      · have hy2z : ψ (y₂ - z) = 0 := ψ_eq_zero_of_le_one h3
        rw [hy2z]
        have hx3v : ψ (x₃ - z) = (x₃ - z) * (x₃ - z - 1) := by unfold ψ; exact if_pos (by omega)
        have hy3v : ψ (y₃ - z) = (y₃ - z) * (y₃ - z - 1) := by unfold ψ; exact if_pos (by omega)
        have hdiff : (x₃ - z) * (x₃ - z - 1) - (y₃ - z) * (y₃ - z - 1) =
            (x₃ - y₃) * (x₃ + y₃ - 2 * z - 1) := by ring
        have hpos : 0 ≤ ψ (x₃ - z) - ψ (y₃ - z) := by
          rw [hx3v, hy3v, hdiff]
          exact mul_nonneg (by omega) (by omega)
        linarith [ψ_nonneg (x₂ - z), ψ_nonneg (x₁ - z)]
      · by_cases h4 : x₂ - z ≤ 1
        · have hx2z : ψ (x₂ - z) = 0 := ψ_eq_zero_of_le_one h4
          have hx1z : ψ (x₁ - z) = 0 := ψ_eq_zero_of_le_one (by omega)
          have hx3v : ψ (x₃ - z) = (x₃ - z) * (x₃ - z - 1) := by unfold ψ; exact if_pos (by omega)
          have hy3v : ψ (y₃ - z) = (y₃ - z) * (y₃ - z - 1) := by unfold ψ; exact if_pos (by omega)
          have hy2v : ψ (y₂ - z) = (y₂ - z) * (y₂ - z - 1) := by unfold ψ; exact if_pos (by omega)
          rw [hx3v, hx2z, hx1z, hy3v, hy2v]
          have heq : (x₃ - z) * (x₃ - z - 1) + 0 + 0
              - (y₃ - z) * (y₃ - z - 1) - (y₂ - z) * (y₂ - z - 1)
              = (z ^ 2 + z) - (x₁ - z) * (x₁ - z - 1) - (x₂ - z) * (x₂ - z - 1) := by
            linarith [hall z]
          rw [heq]
          set a : ℤ := x₂ - 1
          set b : ℤ := y₂ - 1
          have hfa : 0 ≤ (a ^ 2 + a) - (x₁ - a) * (x₁ - a - 1) - (x₂ - a) * (x₂ - a - 1) := by
            have : (a ^ 2 + a) - (x₁ - a) * (x₁ - a - 1) - (x₂ - a) * (x₂ - a - 1) =
                x₁ * (2 * x₂ - x₁ - 1) := by dsimp [a]; ring
            rw [this]
            exact mul_nonneg (by omega) (by omega)
          have hfb : 0 ≤ (b ^ 2 + b) - (x₁ - b) * (x₁ - b - 1) - (x₂ - b) * (x₂ - b - 1) := by
            have : (b ^ 2 + b) - (x₁ - b) * (x₁ - b - 1) - (x₂ - b) * (x₂ - b - 1) =
                (x₃ - y₃) * (x₃ + y₃ - 2 * y₂ + 1) := by
              have hb := hall b
              dsimp [b] at hb ⊢
              linarith
            rw [this]
            exact mul_nonneg (by omega) (by omega)
          have hcomb : (b - a) * ((z ^ 2 + z) - (x₁ - z) * (x₁ - z - 1) - (x₂ - z) * (x₂ - z - 1)) =
              (b - z) * ((a ^ 2 + a) - (x₁ - a) * (x₁ - a - 1) - (x₂ - a) * (x₂ - a - 1)) +
              (z - a) * ((b ^ 2 + b) - (x₁ - b) * (x₁ - b - 1) - (x₂ - b) * (x₂ - b - 1)) +
              (b - a) * (z - a) * (b - z) := by ring
          have hmul_nn : 0 ≤ (b - a) * ((z ^ 2 + z) - (x₁ - z) * (x₁ - z - 1) - (x₂ - z) * (x₂ - z - 1)) := by
            rw [hcomb]
            exact add_nonneg
              (add_nonneg (mul_nonneg (by omega) hfa) (mul_nonneg (by omega) hfb))
              (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega))
          exact nonneg_of_mul_nonneg_right hmul_nn (by omega)
        · by_cases h5 : x₁ - z ≤ 1
          · rw [ψ_eq_zero_of_le_one h5]
            have hx3v : ψ (x₃ - z) = (x₃ - z) * (x₃ - z - 1) := by unfold ψ; exact if_pos (by omega)
            have hx2v : ψ (x₂ - z) = (x₂ - z) * (x₂ - z - 1) := by unfold ψ; exact if_pos (by omega)
            have hy3v : ψ (y₃ - z) = (y₃ - z) * (y₃ - z - 1) := by unfold ψ; exact if_pos (by omega)
            have hy2v : ψ (y₂ - z) = (y₂ - z) * (y₂ - z - 1) := by unfold ψ; exact if_pos (by omega)
            rw [hx3v, hx2v, hy3v, hy2v]
            have heq : (x₃ - z) * (x₃ - z - 1) + (x₂ - z) * (x₂ - z - 1) + 0
                - (y₃ - z) * (y₃ - z - 1) - (y₂ - z) * (y₂ - z - 1)
                = x₁ * (2 * z - x₁ + 1) := by linarith [hall z]
            rw [heq]
            exact mul_nonneg (by omega) (by omega)
          · have hx3v : ψ (x₃ - z) = (x₃ - z) * (x₃ - z - 1) := by unfold ψ; exact if_pos (by omega)
            have hx2v : ψ (x₂ - z) = (x₂ - z) * (x₂ - z - 1) := by unfold ψ; exact if_pos (by omega)
            have hx1v : ψ (x₁ - z) = (x₁ - z) * (x₁ - z - 1) := by unfold ψ; exact if_pos (by omega)
            have hy3v : ψ (y₃ - z) = (y₃ - z) * (y₃ - z - 1) := by unfold ψ; exact if_pos (by omega)
            have hy2v : ψ (y₂ - z) = (y₂ - z) * (y₂ - z - 1) := by unfold ψ; exact if_pos (by omega)
            rw [hx3v, hx2v, hx1v, hy3v, hy2v, hall z]
            exact add_nonneg (sq_nonneg z) (by omega)

private lemma diff_choose_nonneg_and_pos {x₁ x₂ x₃ y₂ y₃ : ℕ}
    (hx1 : 0 < x₁) (hx12 : x₁ ≤ x₂) (hxy : x₂ < y₂) (hy23 : y₂ ≤ y₃) (hyx : y₃ < x₃)
    (hs1 : (x₁ : ℤ) + x₂ + x₃ = y₂ + y₃)
    (hs2 : (x₁ : ℤ) ^ 2 + x₂ ^ 2 + x₃ ^ 2 = y₂ ^ 2 + y₃ ^ 2) (j : ℕ) :
    let h := (x₃.choose j : ℤ) + x₂.choose j + x₁.choose j
      - y₃.choose j - y₂.choose j - (0 : ℕ).choose j
    0 ≤ h ∧ (3 ≤ j → j ≤ x₃ → 0 < h) := by
  intro h
  rcases j with _ | _ | _ | m
  · constructor
    · dsimp [h]; norm_num
    · omega
  · constructor
    · dsimp [h]; simp only [Nat.choose_one_right]; linarith
    · omega
  · constructor
    · dsimp [h]
      have h2 : ∀ n : ℕ, 2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := fun n => by
        have := congrArg (Nat.cast (R := ℤ))
          (by rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
              : 2 * n.choose 2 = n * (n - 1))
        by_cases hn : 1 ≤ n
        · push_cast [Nat.cast_sub hn] at this; exact this
        · have h0 : n = 0 := by omega
          subst h0
          simp
      have h0 := h2 0
      have hx3' := h2 x₃; have hx2' := h2 x₂; have hx1' := h2 x₁
      have hy3' := h2 y₃; have hy2' := h2 y₂
      nlinarith
    · omega
  · have hsum : 2 * h = ∑ p ∈ Finset.range x₃,
        (p.choose m : ℤ) * (ψ ((x₃ : ℤ) - (p + 1 : ℤ)) + ψ ((x₂ : ℤ) - (p + 1 : ℤ))
          + ψ ((x₁ : ℤ) - (p + 1 : ℤ)) - ψ ((y₃ : ℤ) - (p + 1 : ℤ))
          - ψ ((y₂ : ℤ) - (p + 1 : ℤ))) := by
      dsimp [h]
      simp only [sub_zero]
      rw [choose_eq_sum_two_of_le (le_refl x₃),
        choose_eq_sum_two_of_le (show x₂ ≤ x₃ by omega),
        choose_eq_sum_two_of_le (show x₁ ≤ x₃ by omega),
        choose_eq_sum_two_of_le (show y₃ ≤ x₃ by omega),
        choose_eq_sum_two_of_le (show y₂ ≤ x₃ by omega)]
      push_cast
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [← two_mul_choose_two_eq_ψ]
      ring
    have hterm_nonneg : ∀ p ∈ Finset.range x₃,
        0 ≤ (p.choose m : ℤ) * (ψ ((x₃ : ℤ) - (p + 1 : ℤ)) + ψ ((x₂ : ℤ) - (p + 1 : ℤ))
          + ψ ((x₁ : ℤ) - (p + 1 : ℤ)) - ψ ((y₃ : ℤ) - (p + 1 : ℤ))
          - ψ ((y₂ : ℤ) - (p + 1 : ℤ))) := fun p _ =>
      mul_nonneg (Nat.cast_nonneg _)
        (g_nonneg (by exact_mod_cast hx1) (by exact_mod_cast hx12) (by exact_mod_cast hxy)
          (by exact_mod_cast hy23) (by exact_mod_cast hyx) hs1 hs2 (by omega))
    constructor
    · have := Finset.sum_nonneg hterm_nonneg
      linarith
    · intro _ hle
      have hx3_ge : 3 ≤ x₃ := by omega
      have hmem : x₃ - 3 ∈ Finset.range x₃ := Finset.mem_range.mpr (by omega)
      have hpos_g : 0 < ψ ((x₃ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ))
          + ψ ((x₂ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ))
          + ψ ((x₁ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ))
          - ψ ((y₃ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ))
          - ψ ((y₂ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ)) := by
        have hx3v : ψ ((x₃ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ)) = 2 := by
          have : (x₃ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ) = 2 := by omega
          rw [this]; norm_num [ψ]
        have hy3v : ψ ((y₃ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ)) = 0 :=
          ψ_eq_zero_of_le_one (by omega)
        have hy2v : ψ ((y₂ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ)) = 0 :=
          ψ_eq_zero_of_le_one (by omega)
        rw [hx3v, hy3v, hy2v]
        linarith [ψ_nonneg ((x₂ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ)),
          ψ_nonneg ((x₁ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ))]
      have hpos_c : (0 : ℤ) < ((x₃ - 3).choose m : ℤ) := by
        exact_mod_cast Nat.choose_pos (by omega : m ≤ x₃ - 3)
      have hpos_sum := Finset.single_le_sum hterm_nonneg hmem
      have hpos_term : 0 < ((x₃ - 3).choose m : ℤ) *
          (ψ ((x₃ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ)) + ψ ((x₂ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ))
            + ψ ((x₁ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ)) - ψ ((y₃ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ))
            - ψ ((y₂ : ℤ) - ((x₃ - 3 : ℕ) + 1 : ℤ))) :=
        mul_pos hpos_c hpos_g
      linarith

private lemma vandermonde (a b m : ℕ) :
    (a + b).choose m = ∑ i ∈ Finset.range (m + 1), a.choose i * b.choose (m - i) := by
  induction a generalizing m with
  | zero =>
    rw [zero_add, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ m))).elim
  | succ a ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [show a + 1 + b = (a + b) + 1 by omega, Nat.choose_succ_succ, ih m, ih (m + 1)]
      rw [Finset.sum_range_succ' (fun i => (a + 1).choose i * b.choose (m + 1 - i)) (m + 1)]
      simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul, Nat.choose_succ_succ, add_mul,
        Finset.sum_add_distrib, Nat.succ_sub_succ]
      rw [Finset.sum_range_succ' (fun i => a.choose i * b.choose (m + 1 - i)) (m + 1)]
      simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul, Nat.succ_sub_succ]
      ring

private lemma faces_sub_eq (r₁ s₁ t₁ r₂ s₂ t₂ c f₁ f₂ k : ℕ)
    (htop : r₂ + s₂ + t₂ = r₁ + s₁ + t₁)
    (hs2' : s₂ + t₂ + 1 = (t₁ + 1) + f₁)
    (hr2' : r₂ + t₂ + 1 = (t₁ + 1) + f₂)
    (ht2' : t₂ + 1 = (t₁ + 1) + c) :
    OMA.S_mo_363686_c2.faces r₂ s₂ t₂ k - OMA.S_mo_363686_c2.faces r₁ s₁ t₁ k =
      ∑ i ∈ Finset.range (k + 3), ((t₁ + 1).choose i : ℤ) *
        ((s₁.choose (k + 2 - i) : ℤ) + r₁.choose (k + 2 - i) + c.choose (k + 2 - i)
          - f₁.choose (k + 2 - i) - f₂.choose (k + 2 - i) - (0 : ℕ).choose (k + 2 - i)) := by
  unfold OMA.S_mo_363686_c2.faces
  have h1 : s₁ + t₁ + 1 = (t₁ + 1) + s₁ := by omega
  have h2 : r₁ + t₁ + 1 = (t₁ + 1) + r₁ := by omega
  have h3 : r₂ + s₂ + t₂ + 2 = r₁ + s₁ + t₁ + 2 := by omega
  rw [h3, hs2', hr2', ht2', h1, h2]
  have hV : ∀ a : ℕ, (((t₁ + 1) + a).choose (k + 2) : ℤ) =
      ∑ i ∈ Finset.range (k + 3), ((t₁ + 1).choose i : ℤ) * (a.choose (k + 2 - i) : ℤ) := fun a => by
    rw [vandermonde]; push_cast; rfl
  have h0 : ((t₁ + 1).choose (k + 2) : ℤ) =
      ∑ i ∈ Finset.range (k + 3), ((t₁ + 1).choose i : ℤ) * ((0 : ℕ).choose (k + 2 - i) : ℤ) := by
    simpa only [Nat.add_zero] using hV 0
  have hcancel : ∀ A B C D E F G : ℤ, (A - B - C + D) - (A - E - F + G) = E + F + D - B - C - G :=
    fun _ _ _ _ _ _ _ => by ring
  rw [hcancel, hV s₁, hV r₁, hV c, hV f₁, hV f₂, h0]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma faces_lt_of_params {r₁ s₁ t₁ r₂ s₂ t₂ c f₁ f₂ x₁ x₂ k : ℕ}
    (htop : r₂ + s₂ + t₂ = r₁ + s₁ + t₁)
    (hs2' : s₂ + t₂ + 1 = (t₁ + 1) + f₁)
    (hr2' : r₂ + t₂ + 1 = (t₁ + 1) + f₂)
    (ht2' : t₂ + 1 = (t₁ + 1) + c)
    (hx1 : 0 < x₁) (hx12 : x₁ ≤ x₂) (hxy : x₂ < f₂) (hy23 : f₂ ≤ f₁) (hyx : f₁ < s₁)
    (hs1 : (x₁ : ℤ) + x₂ + s₁ = f₂ + f₁)
    (hs2 : (x₁ : ℤ) ^ 2 + x₂ ^ 2 + s₁ ^ 2 = f₂ ^ 2 + f₁ ^ 2)
    (hmin : x₁ = min r₁ c) (hmax : x₂ = max r₁ c)
    (hk2 : 2 ≤ k) (hklt : k < s₁ + t₁) (hs1_ge3 : 3 ≤ s₁) :
    OMA.S_mo_363686_c2.faces r₁ s₁ t₁ k < OMA.S_mo_363686_c2.faces r₂ s₂ t₂ k := by
  have hdiff_eq : OMA.S_mo_363686_c2.faces r₂ s₂ t₂ k - OMA.S_mo_363686_c2.faces r₁ s₁ t₁ k =
      ∑ i ∈ Finset.range (k + 3), ((t₁ + 1).choose i : ℤ) *
        ((s₁.choose (k + 2 - i) : ℤ) + x₂.choose (k + 2 - i) + x₁.choose (k + 2 - i)
          - f₁.choose (k + 2 - i) - f₂.choose (k + 2 - i) - (0 : ℕ).choose (k + 2 - i)) := by
    rw [faces_sub_eq r₁ s₁ t₁ r₂ s₂ t₂ c f₁ f₂ k htop hs2' hr2' ht2']
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxpair : (r₁.choose (k + 2 - i) : ℤ) + c.choose (k + 2 - i) =
        x₂.choose (k + 2 - i) + x₁.choose (k + 2 - i) := by
      rw [hmin, hmax]
      rcases le_total r₁ c with h | h
      · rw [min_eq_left h, max_eq_right h, add_comm]
      · rw [min_eq_right h, max_eq_left h]
    rw [add_assoc (s₁.choose (k + 2 - i) : ℤ), hxpair, ← add_assoc]
  have hnonneg : ∀ i ∈ Finset.range (k + 3),
      0 ≤ ((t₁ + 1).choose i : ℤ) *
        ((s₁.choose (k + 2 - i) : ℤ) + x₂.choose (k + 2 - i) + x₁.choose (k + 2 - i)
          - f₁.choose (k + 2 - i) - f₂.choose (k + 2 - i) - (0 : ℕ).choose (k + 2 - i)) := fun i _ =>
    mul_nonneg (Nat.cast_nonneg _)
      (diff_choose_nonneg_and_pos hx1 hx12 hxy hy23 hyx hs1 hs2 (k + 2 - i)).1
  let i₀ : ℕ := min (t₁ + 1) (k - 1)
  have hmem : i₀ ∈ Finset.range (k + 3) :=
    Finset.mem_range.mpr (lt_of_le_of_lt (min_le_right _ _) (by omega))
  have hpos_c : (0 : ℤ) < ((t₁ + 1).choose i₀ : ℤ) := by
    exact_mod_cast Nat.choose_pos (min_le_left _ _)
  have hpos_h : 0 < (s₁.choose (k + 2 - i₀) : ℤ) + x₂.choose (k + 2 - i₀) + x₁.choose (k + 2 - i₀)
      - f₁.choose (k + 2 - i₀) - f₂.choose (k + 2 - i₀) - (0 : ℕ).choose (k + 2 - i₀) :=
    (diff_choose_nonneg_and_pos hx1 hx12 hxy hy23 hyx hs1 hs2 (k + 2 - i₀)).2
      (by
        have hi : i₀ ≤ k - 1 := min_le_right _ _
        omega)
      (by
        rcases le_total (t₁ + 1) (k - 1) with h | h
        · have : i₀ = t₁ + 1 := min_eq_left h; omega
        · have : i₀ = k - 1 := min_eq_right h; omega)
  have hle := Finset.single_le_sum hnonneg hmem
  have hpos_term := mul_pos hpos_c hpos_h
  linarith only [hdiff_eq, hle, hpos_term]

end OMA.P_mo_363686_c2

theorem OMA.solution : type_of% @OMA.S_mo_363686_c2.main := by
  intro d r₁ s₁ t₁ r₂ s₂ t₂ _hd hr₁ hr12 hs₂ hs21 hrs₁ hrs₂ hd1 hd2 hm1 hm2 k hk2 hkd
  have hr1_ge2 : 2 ≤ r₁ := by
    by_contra h
    have h1 : r₁ = 1 := by omega
    subst h1
    omega
  have hsum_lt : r₂ + s₂ < r₁ + s₁ := by
    have hmul : (r₁ : ℤ) * s₁ = r₂ * s₂ := by exact_mod_cast hm1.symm.trans hm2
    have hsq : ((s₂ : ℤ) - r₂) ^ 2 < ((s₁ : ℤ) - r₁) ^ 2 := by
      have h1 : (s₂ : ℤ) - r₂ < (s₁ : ℤ) - r₁ := by omega
      have h0 : 0 ≤ (s₂ : ℤ) - r₂ := by omega
      have := mul_lt_mul'' h1 h1 h0 h0
      simpa only [sq] using this
    have hsqsum : ((s₂ : ℤ) + r₂) ^ 2 < ((s₁ : ℤ) + r₁) ^ 2 := by
      have h1 : ((s₁ : ℤ) + r₁) ^ 2 - ((s₂ : ℤ) + r₂) ^ 2 =
          ((s₁ : ℤ) - r₁) ^ 2 - ((s₂ : ℤ) - r₂) ^ 2 := by linear_combination 4 * hmul
      linarith only [hsq, h1]
    by_contra h
    have hle : (s₁ : ℤ) + r₁ ≤ (s₂ : ℤ) + r₂ := by omega
    have hmul_le := mul_le_mul hle hle (by omega) (by omega)
    rw [← sq, ← sq] at hmul_le
    linarith only [hsqsum, hmul_le]
  have ht12 : t₁ < t₂ := by omega
  constructor
  · intro hklt
    let c : ℕ := t₂ - t₁
    let f₁ : ℕ := s₂ + c
    let f₂ : ℕ := r₂ + c
    let x₁ : ℕ := min r₁ c
    let x₂ : ℕ := max r₁ c
    have hpair1 : (x₁ : ℤ) + x₂ = (r₁ : ℤ) + c := by dsimp [x₁, x₂]; omega
    have hpair2 : (x₁ : ℤ) ^ 2 + x₂ ^ 2 = (r₁ : ℤ) ^ 2 + c ^ 2 := by
      dsimp [x₁, x₂]
      rcases le_total r₁ c with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]; ring
    have hmul : (r₁ : ℤ) * s₁ = r₂ * s₂ := by exact_mod_cast hm1.symm.trans hm2
    have hf1z : (f₁ : ℤ) = r₁ + s₁ - r₂ := by dsimp [f₁, c]; omega
    have hf2z : (f₂ : ℤ) = r₁ + s₁ - s₂ := by dsimp [f₂, c]; omega
    have hcz : (c : ℤ) = r₁ + s₁ - r₂ - s₂ := by dsimp [c]; omega
    have hs1 : (x₁ : ℤ) + x₂ + s₁ = f₂ + f₁ := by linarith only [hpair1, hf1z, hf2z, hcz]
    have hs2 : (x₁ : ℤ) ^ 2 + x₂ ^ 2 + s₁ ^ 2 = f₂ ^ 2 + f₁ ^ 2 := by
      have hr : (r₁ : ℤ) ^ 2 + c ^ 2 + s₁ ^ 2 = f₂ ^ 2 + f₁ ^ 2 := by
        rw [hf1z, hf2z, hcz]
        linear_combination -2 * hmul
      linarith only [hpair2, hr]
    exact OMA.P_mo_363686_c2.faces_lt_of_params
      (by omega) (by dsimp [f₁, c]; omega) (by dsimp [f₂, c]; omega) (by dsimp [c]; omega)
      (by dsimp [x₁, c]; omega) min_le_max (by dsimp [x₂, f₂, c]; omega)
      (by dsimp [f₂, f₁]; omega) (by dsimp [f₁, c]; omega)
      hs1 hs2 rfl rfl hk2 (by omega) (by omega)
  · intro hkge
    unfold OMA.S_mo_363686_c2.faces
    have htop : r₁ + s₁ + t₁ + 2 = r₂ + s₂ + t₂ + 2 := by omega
    rw [htop,
      Nat.choose_eq_zero_of_lt (show s₁ + t₁ + 1 < k + 2 by omega),
      Nat.choose_eq_zero_of_lt (show r₁ + t₁ + 1 < k + 2 by omega),
      Nat.choose_eq_zero_of_lt (show t₁ + 1 < k + 2 by omega),
      Nat.choose_eq_zero_of_lt (show s₂ + t₂ + 1 < k + 2 by omega),
      Nat.choose_eq_zero_of_lt (show r₂ + t₂ + 1 < k + 2 by omega),
      Nat.choose_eq_zero_of_lt (show t₂ + 1 < k + 2 by omega)]
