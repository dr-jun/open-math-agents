import OMAStatements.S_mo_250339

namespace OMA.P_mo_250339

private lemma proof (a b : ℝ) (ha : 1 < a) (hb : 1 < b) :
    Summable (fun i : ℕ => a ^ i * (1 / b) ^ (2 ^ i)) := by
  have hbp : 0 < b := by linarith
  have hinv_lt : 1 / b < 1 := by rw [div_lt_one hbp]; exact hb
  have hinv_pos : 0 < 1 / b := by positivity
  have hlim : Filter.Tendsto (fun i : ℕ => a * (1 / b) ^ (i + 1)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hinv_pos.le hinv_lt
    have h2 := h1.comp (Filter.tendsto_add_atTop_nat 1)
    simpa using h2.const_mul a
  have hlt_half : ∀ᶠ i : ℕ in Filter.atTop, a * (1 / b) ^ (i + 1) ≤ 1 / 2 :=
    hlim.eventually (ge_mem_nhds (by norm_num))
  rw [Filter.eventually_atTop] at hlt_half
  obtain ⟨N, hN⟩ := hlt_half
  have hle_step : ∀ k : ℕ, a ^ (N + k) * (1 / b) ^ (2 ^ (N + k)) ≤
      (a ^ N * (1 / b) ^ (2 ^ N)) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : 2 ^ (N + k + 1) = 2 ^ (N + k) + 2 ^ (N + k) := by rw [pow_succ]; omega
      have h2ge : N + k + 1 ≤ 2 ^ (N + k) := Nat.lt_two_pow_self
      have hfac : a * (1 / b) ^ (2 ^ (N + k)) ≤ 1 / 2 := by
        calc a * (1 / b) ^ (2 ^ (N + k))
            ≤ a * (1 / b) ^ (N + k + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hinv_pos.le hinv_lt.le h2ge) (by positivity)
          _ ≤ 1 / 2 := hN (N + k) (by omega)
      have hadd : N + (k + 1) = N + k + 1 := by omega
      calc a ^ (N + (k + 1)) * (1 / b) ^ (2 ^ (N + (k + 1)))
          = a ^ (N + k + 1) * (1 / b) ^ (2 ^ (N + k + 1)) := by rw [hadd]
        _ = (a ^ (N + k) * a) * ((1 / b) ^ (2 ^ (N + k)) * (1 / b) ^ (2 ^ (N + k))) := by
            rw [pow_succ a (N + k), hpow, pow_add (1 / b)]
        _ = (a ^ (N + k) * (1 / b) ^ (2 ^ (N + k))) * (a * (1 / b) ^ (2 ^ (N + k))) := by ring
        _ ≤ ((a ^ N * (1 / b) ^ (2 ^ N)) * (1 / 2 : ℝ) ^ k) * (1 / 2) := by
            exact mul_le_mul ih hfac (by positivity) (by positivity)
        _ = (a ^ N * (1 / b) ^ (2 ^ N)) * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (a ^ N * (1 / b) ^ (2 ^ N)))
  rw [Nat.add_comm k N]
  exact hle_step k

end OMA.P_mo_250339

theorem OMA.solution : type_of% @OMA.S_mo_250339.main :=
  OMA.P_mo_250339.proof
