import OMAStatements.S_mo_225699

namespace OMA.P_mo_225699

private lemma proof : ∀ p : ℕ, Nat.Prime p → 7 ≤ p →
    (2 ≤ 3 ∧ ((3 : ℤ)) ^ 2 = 1 ^ p + 2 ^ 3 * 1 ^ p ∧ ((-3 : ℤ)) ^ 2 = 1 ^ p + 2 ^ 3 * 1 ^ p) ∧
    (2 ≤ p - 3 ∧ (3 * 2 ^ ((p - 3) / 2) : ℤ) ^ 2 = 2 ^ p + 2 ^ (p - 3) * 1 ^ p) := by
  intro p hp h7
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  have hp3 : (p - 3) / 2 * 2 = p - 3 := by omega
  have hpow : (2 : ℤ) ^ p = 2 ^ (p - 3) * 2 ^ 3 := by
    rw [← pow_add]; congr 1; omega
  refine ⟨⟨by omega, by norm_num, by norm_num⟩, ⟨by omega, ?_⟩⟩
  rw [mul_pow, ← pow_mul, hp3, hpow]
  norm_num
  ring

end OMA.P_mo_225699

theorem OMA.solution : type_of% @OMA.S_mo_225699.main :=
  OMA.P_mo_225699.proof
