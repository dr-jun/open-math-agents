import OMAStatements.S_mse_4906692

namespace OMA.P_mse_4906692

open Filter

private lemma term_bound (C s : ℝ) (hC : 0 < C)
    (h : ∀ n : ℕ, 0 < n → C * (n : ℝ) ^ s ≤ |Real.sin n|) (n : ℕ) (hn : 0 < n) :
    0 ≤ OMA.S_mse_4906692.term n ∧
    OMA.S_mse_4906692.term n ≤ (1 / C ^ 2) * (1 / (n : ℝ) ^ (3 + 2 * s)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlow : 0 < C * (n : ℝ) ^ s := by positivity
  have hsq : (C * (n : ℝ) ^ s) ^ 2 ≤ (Real.sin n) ^ 2 := by
    have := mul_self_le_mul_self (le_of_lt hlow) (h n hn)
    simpa [sq, sq_abs] using this
  have hsin_pos : 0 < (Real.sin n) ^ 2 := lt_of_lt_of_le (by positivity) hsq
  unfold OMA.S_mse_4906692.term
  refine ⟨by positivity, ?_⟩
  have hrhs : (1 / C ^ 2) * (1 / (n : ℝ) ^ (3 + 2 * s)) =
      1 / ((n : ℝ) ^ 3 * (C * (n : ℝ) ^ s) ^ 2) := by
    have hpow : (n : ℝ) ^ (3 + 2 * s) = (n : ℝ) ^ 3 * ((n : ℝ) ^ s) ^ 2 := by
      rw [Real.rpow_add hn_pos, Real.rpow_ofNat, ← Real.rpow_natCast ((n : ℝ) ^ s) 2, ← Real.rpow_mul (le_of_lt hn_pos)]
      congr 2; push_cast; ring
    rw [hpow, mul_pow]
    field_simp [ne_of_gt hC]
  rw [hrhs]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq (by positivity))

private lemma proof (C s : ℝ) (hC : 0 < C)
    (h : ∀ n : ℕ, 0 < n → C * (n : ℝ) ^ s ≤ |Real.sin n|) :
    ((-3 / 2 : ℝ) < s → Tendsto OMA.S_mse_4906692.term atTop (nhds 0)) ∧
    ((-1 : ℝ) < s → Summable OMA.S_mse_4906692.term) := by
  constructor
  · intro hs
    have hexp : 0 < 3 + 2 * s := by linarith
    have ht_dom : Tendsto (fun n : ℕ => (1 / C ^ 2) * (1 / (n : ℝ) ^ (3 + 2 * s))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ (3 + 2 * s))⁻¹) atTop (nhds 0) :=
        (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop |>.inv_tendsto_atTop
      simpa [one_div] using h1.const_mul (C ^ 2)⁻¹
    refine squeeze_zero' ?_ ?_ ht_dom
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (term_bound C s hC h n hn).1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (term_bound C s hC h n hn).2
  · intro hs
    have hexp : 1 < 3 + 2 * s := by linarith
    have hsum_dom : Summable (fun n : ℕ => (1 / C ^ 2) * (1 / (n : ℝ) ^ (3 + 2 * s))) :=
      (Real.summable_one_div_nat_rpow.mpr hexp).mul_left (1 / C ^ 2)
    have hsum_shift : Summable (fun n : ℕ => OMA.S_mse_4906692.term (n + 1)) :=
      Summable.of_nonneg_of_le
        (fun n => (term_bound C s hC h (n + 1) (Nat.succ_pos n)).1)
        (fun n => (term_bound C s hC h (n + 1) (Nat.succ_pos n)).2)
        ((summable_nat_add_iff 1).mpr hsum_dom)
    exact (summable_nat_add_iff 1).mp hsum_shift

end OMA.P_mse_4906692

theorem OMA.solution : type_of% @OMA.S_mse_4906692.main :=
  OMA.P_mse_4906692.proof
