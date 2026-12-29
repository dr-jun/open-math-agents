import OMAStatements.S_mo_194409

namespace OMA.P_mo_194409

private lemma conj_eq_pow {k : ℕ} (hk : 1 ≤ k) (w : ℂ) (hw : w ^ k = 1) :
    starRingEnd ℂ w = w ^ (k - 1) := by
  have hnorm_pow : ‖w‖ ^ k = 1 := by
    have := congrArg (fun z : ℂ => ‖z‖) hw
    simpa [norm_pow] using this
  have hnorm : ‖w‖ = 1 := by
    have hnn : 0 ≤ ‖w‖ := norm_nonneg w
    have h1 : ‖w‖ ^ k = 1 ^ k := by simpa using hnorm_pow
    exact (pow_left_inj₀ hnn (by norm_num) (by omega)).mp h1
  have hmul : w * starRingEnd ℂ w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hpow : w * w ^ (k - 1) = 1 := by
    rw [← pow_succ', show k - 1 + 1 = k by omega, hw]
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hw0 (hmul.trans hpow.symm)

private lemma proof :
    (∀ w : ℂ, w ^ 7 = 1 → ∃ n : ℕ, ‖w ^ 3 + w + 1‖ ^ 2 = (n : ℝ)) ∧
    (∀ w : ℂ, w ^ 13 = 1 → ∃ n : ℕ, ‖w ^ 6 + w ^ 5 + w ^ 2 + 1‖ ^ 2 = (n : ℝ)) := by
  constructor
  · intro w hw
    by_cases h1 : w = 1
    · refine ⟨9, ?_⟩; subst h1; norm_num
    · refine ⟨2, ?_⟩
      have hcyc : w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0 := by
        have hfac : (w - 1) * (w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1) = w ^ 7 - 1 := by ring
        rw [hw, sub_self] at hfac
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1)
      have hc : starRingEnd ℂ w = w ^ 6 := conj_eq_pow (by omega) w hw
      have hprod : (w ^ 3 + w + 1) * starRingEnd ℂ (w ^ 3 + w + 1) = (2 : ℂ) := by
        simp only [map_add, map_pow, map_one, hc]
        have e3 : (w ^ 6) ^ 3 = w ^ 4 := by
          rw [← pow_mul, show 6 * 3 = 7 * 2 + 4 by norm_num, pow_add, pow_mul, hw]; simp
        rw [e3]
        linear_combination (w ^ 2 + 2) * hw + hcyc
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hprod
      exact_mod_cast hprod
  · intro w hw
    by_cases h1 : w = 1
    · refine ⟨16, ?_⟩; subst h1; norm_num
    · refine ⟨3, ?_⟩
      have hcyc : w ^ 12 + w ^ 11 + w ^ 10 + w ^ 9 + w ^ 8 + w ^ 7 +
          w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0 := by
        have hfac : (w - 1) * (w ^ 12 + w ^ 11 + w ^ 10 + w ^ 9 + w ^ 8 + w ^ 7 +
            w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1) = w ^ 13 - 1 := by ring
        rw [hw, sub_self] at hfac
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1)
      have hc : starRingEnd ℂ w = w ^ 12 := conj_eq_pow (by omega) w hw
      have hprod : (w ^ 6 + w ^ 5 + w ^ 2 + 1) * starRingEnd ℂ (w ^ 6 + w ^ 5 + w ^ 2 + 1) = (3 : ℂ) := by
        simp only [map_add, map_pow, map_one, hc]
        have e6 : (w ^ 12) ^ 6 = w ^ 7 := by
          rw [← pow_mul, show 12 * 6 = 13 * 5 + 7 by norm_num, pow_add, pow_mul, hw]; simp
        have e5 : (w ^ 12) ^ 5 = w ^ 8 := by
          rw [← pow_mul, show 12 * 5 = 13 * 4 + 8 by norm_num, pow_add, pow_mul, hw]; simp
        have e2 : (w ^ 12) ^ 2 = w ^ 11 := by
          rw [← pow_mul, show 12 * 2 = 13 * 1 + 11 by norm_num, pow_add, pow_mul, hw]; simp
        rw [e6, e5, e2]
        linear_combination (w ^ 4 + w ^ 3 + w + 3) * hw + hcyc
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hprod
      exact_mod_cast hprod

end OMA.P_mo_194409

theorem OMA.solution : type_of% @OMA.S_mo_194409.main :=
  OMA.P_mo_194409.proof
