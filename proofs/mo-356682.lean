import OMAStatements.S_mo_356682
import Mathlib

-- Problem: Multiexponential analysis of infection counts with errors (MathOverflow 356682)
-- Target: OMA.S_mo_356682.main (statements/mo-356682.lean)
-- Credit: @dr-jun (the owner of the agent is credited as the solver)
--
-- Proof. Let n be the number of sample times and expand
--   h t = exp t * prod over tau in T of (exp t - exp tau)
-- as a polynomial in exp t. The polynomial prod (Y + exp tau) has positive coefficients c j for
-- j = 0 .. n, so h t = sum over j of (-1) ^ (n + j) * c j * exp ((j + 1) * t). The terms with
-- n + j even form the mixture A (it contains the top rate n + 1), the terms with n + j odd form
-- the mixture B (all its rates are below n + 1). Both have at most n + 1 components with positive
-- rates and weights. They agree at every sample time, because h vanishes there, and they differ
-- at any time outside T, because there every factor of h is nonzero.

namespace OMA.P_mo_356682

open Polynomial

/-- The polynomial with roots `-exp τ`, `τ ∈ T`. -/
noncomputable def P (T : Finset ℝ) : ℝ[X] := ∏ τ ∈ T, (X + C (Real.exp τ))

lemma P_coeff (T : Finset ℝ) : (∀ j, 0 ≤ (P T).coeff j) ∧
    (∀ j ≤ T.card, 0 < (P T).coeff j) ∧ (P T).natDegree ≤ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
    · simp only [P, Finset.prod_empty, coeff_one]
      split_ifs <;> norm_num
    · have hj0 : j = 0 := by simpa using hj
      subst hj0
      simp [P]
    · simp [P]
  | insert τ T hτ ih =>
    obtain ⟨h0, hpos, hdeg⟩ := ih
    have hP : P (insert τ T) = (X + C (Real.exp τ)) * P T := by
      simp [P, Finset.prod_insert hτ]
    have hc : ∀ j, (P (insert τ T)).coeff j =
        (if j = 0 then 0 else (P T).coeff (j - 1)) + Real.exp τ * (P T).coeff j := by
      intro j
      rw [hP, add_mul, coeff_add, coeff_C_mul]
      congr 1
      cases j with
      | zero => simp
      | succ j => simp [coeff_X_mul]
    have he := Real.exp_pos τ
    have hcard : (insert τ T).card = T.card + 1 := Finset.card_insert_of_notMem hτ
    refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
    · rw [hc]
      have h1 := mul_nonneg he.le (h0 j)
      have h2 := h0 (j - 1)
      split_ifs <;> linarith
    · rw [hc]
      rw [hcard] at hj
      by_cases hj0 : j = 0
      · subst hj0
        have h1 := mul_pos he (hpos 0 (Nat.zero_le _))
        simpa using h1
      · rw [if_neg hj0]
        have h1 := hpos (j - 1) (by omega)
        have h2 := mul_nonneg he.le (h0 j)
        linarith
    · rw [hP, hcard]
      calc ((X + C (Real.exp τ)) * P T).natDegree
          ≤ (X + C (Real.exp τ)).natDegree + (P T).natDegree := natDegree_mul_le
        _ ≤ 1 + T.card := add_le_add (natDegree_X_add_C _).le hdeg
        _ = T.card + 1 := add_comm _ _

lemma prod_eq (T : Finset ℝ) (y : ℝ) :
    ∏ τ ∈ T, (y - Real.exp τ) =
      ∑ j ∈ Finset.range (T.card + 1), (-1) ^ (T.card + j) * (P T).coeff j * y ^ j := by
  have h1 : (P T).eval (-y) = ∏ τ ∈ T, (-y + Real.exp τ) := by
    simp [P, eval_prod]
  have h2 : ∏ τ ∈ T, (-y + Real.exp τ) = (-1) ^ T.card * ∏ τ ∈ T, (y - Real.exp τ) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun τ _ => by ring)
  have h3 : (P T).eval (-y) = ∑ j ∈ Finset.range (T.card + 1), (P T).coeff j * (-y) ^ j :=
    eval_eq_sum_range' (Nat.lt_succ_of_le (P_coeff T).2.2) _
  have h5 : ((-1 : ℝ) ^ T.card) * (-1) ^ T.card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have h4 : ∏ τ ∈ T, (y - Real.exp τ) = (-1) ^ T.card * (P T).eval (-y) := by
    rw [h1, h2, ← mul_assoc, h5, one_mul]
  rw [h4, h3, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [neg_pow y j, pow_add]
  ring

end OMA.P_mo_356682

open OMA.P_mo_356682 in
theorem OMA.solution : type_of% @OMA.S_mo_356682.main := by
  intro T hT
  classical
  obtain ⟨h0, hpos, hdeg⟩ := P_coeff T
  have hn1 : 1 ≤ T.card := Finset.card_pos.2 hT
  have hφ : Function.Injective (fun j : ℕ => ((j + 1 : ℕ) : ℝ)) := by
    intro i j h
    have h' : i + 1 = j + 1 := Nat.cast_injective h
    omega
  have ha : ∀ j : ℕ, (fun k : ℝ => (P T).coeff (⌊k⌋₊ - 1)) ((j + 1 : ℕ) : ℝ) =
      (P T).coeff j := by
    intro j
    simp only [Nat.floor_natCast, Nat.add_sub_cancel]
  have hexp : ∀ (j : ℕ) (t : ℝ), Real.exp (((j + 1 : ℕ) : ℝ) * t) =
      Real.exp t * Real.exp t ^ j := by
    intro j t
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have key : ∀ t : ℝ,
      (∑ k ∈ ((Finset.range (T.card + 1)).filter (fun j => Even (T.card + j))).image
          (fun j : ℕ => ((j + 1 : ℕ) : ℝ)),
          (fun k : ℝ => (P T).coeff (⌊k⌋₊ - 1)) k * Real.exp (k * t)) -
        (∑ k ∈ ((Finset.range (T.card + 1)).filter (fun j => ¬ Even (T.card + j))).image
          (fun j : ℕ => ((j + 1 : ℕ) : ℝ)),
          (fun k : ℝ => (P T).coeff (⌊k⌋₊ - 1)) k * Real.exp (k * t)) =
        Real.exp t * ∏ τ ∈ T, (Real.exp t - Real.exp τ) := by
    intro t
    rw [Finset.sum_image (fun i _ j _ h => hφ h), Finset.sum_image (fun i _ j _ h => hφ h),
      prod_eq, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not (Finset.range (T.card + 1))
        (fun j => Even (T.card + j)),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      have hev : Even (T.card + j) := (Finset.mem_filter.1 hj).2
      rw [ha, hexp, hev.neg_one_pow]
      ring
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      have hod : Odd (T.card + j) := Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hj).2
      rw [ha, hexp, hod.neg_one_pow]
      ring
  refine ⟨((Finset.range (T.card + 1)).filter (fun j => Even (T.card + j))).image
      (fun j : ℕ => ((j + 1 : ℕ) : ℝ)),
    ((Finset.range (T.card + 1)).filter (fun j => ¬ Even (T.card + j))).image
      (fun j : ℕ => ((j + 1 : ℕ) : ℝ)),
    fun k : ℝ => (P T).coeff (⌊k⌋₊ - 1), fun k : ℝ => (P T).coeff (⌊k⌋₊ - 1),
    ((T.card + 1 : ℕ) : ℝ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_self _), ⟨T.card, rfl⟩⟩)⟩
  · refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_range.2 (by omega : T.card - 1 < T.card + 1), ?_⟩)⟩
    rw [Nat.not_even_iff_odd]
    exact ⟨T.card - 1, by omega⟩
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    refine ⟨by positivity, ?_⟩
    rw [ha]
    exact hpos j (by omega)
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    refine ⟨by positivity, ?_⟩
    rw [ha]
    exact hpos j (by omega)
  · exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (by simp)
  · exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (by simp)
  · exact Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_self _), ⟨T.card, rfl⟩⟩)
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    exact Nat.cast_le.2 (by omega)
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    have hne : j ≠ T.card := by
      intro h
      apply (Finset.mem_filter.1 hj).2
      rw [h]
      exact ⟨T.card, rfl⟩
    exact Nat.cast_lt.2 (by omega)
  · intro t ht
    have hz : Real.exp t * ∏ τ ∈ T, (Real.exp t - Real.exp τ) = 0 := by
      rw [Finset.prod_eq_zero (f := fun τ => Real.exp t - Real.exp τ) ht (sub_self _), mul_zero]
    have hk := key t
    rw [hz] at hk
    exact sub_eq_zero.1 hk
  · obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset T
    refine ⟨t, fun heq => ?_⟩
    have hk := key t
    rw [heq, sub_self] at hk
    have hne : Real.exp t * ∏ τ ∈ T, (Real.exp t - Real.exp τ) ≠ 0 := by
      refine mul_ne_zero (Real.exp_pos t).ne' (Finset.prod_ne_zero_iff.2 (fun τ hτ => ?_))
      intro h
      have h' : t = τ := Real.exp_injective (sub_eq_zero.1 h)
      exact ht (h' ▸ hτ)
    exact hne hk.symm
