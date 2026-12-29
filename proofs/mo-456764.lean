import OMAStatements.S_mo_456764

namespace OMA.P_mo_456764

private lemma proof (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (a : ℤ) :
    ∃ m : ℤ, (a : ℚ) ^ (k + 1) * ((a : ℚ) ^ (2 * k) - 1) * (bernoulli (2 * k) : ℚ) / (2 * k : ℚ) = m := by
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · have hb2 : bernoulli 2 = (1 / 6 : ℚ) := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
    have hd12 : (12 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) := by
      have h3 : (3 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) := by
        set q := a / 3
        have hr : a = 3 * q ∨ a = 3 * q + 1 ∨ a = 3 * q + 2 := by omega
        rcases hr with ha | ha | ha
        · exact ⟨q * (3 * q) * (a ^ 2 - 1), by rw [ha]; ring⟩
        · exact ⟨a ^ 2 * (3 * q ^ 2 + 2 * q), by rw [ha]; ring⟩
        · exact ⟨a ^ 2 * (3 * q ^ 2 + 4 * q + 1), by rw [ha]; ring⟩
      have h4 : (4 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) := by
        set q := a / 2
        have hr : a = 2 * q ∨ a = 2 * q + 1 := by omega
        rcases hr with ha | ha
        · exact ⟨q ^ 2 * (a ^ 2 - 1), by rw [ha]; ring⟩
        · exact ⟨a ^ 2 * (q ^ 2 + q), by rw [ha]; ring⟩
      simpa using (by decide : IsCoprime (3 : ℤ) 4).mul_dvd h3 h4
    obtain ⟨m, hm⟩ := hd12
    refine ⟨m, ?_⟩
    rw [show 2 * 1 = 2 by rfl, hb2]
    have hq : (a : ℚ) ^ 2 * ((a : ℚ) ^ 2 - 1) = 12 * (m : ℚ) := by exact_mod_cast hm
    push_cast; linarith
  · have hb4 : bernoulli 4 = (-1 / 30 : ℚ) := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]
    have hd120 : (120 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
      have h3 : (3 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
        set q := a / 3
        have hr : a = 3 * q ∨ a = 3 * q + 1 ∨ a = 3 * q + 2 := by omega
        rcases hr with ha | ha | ha
        · exact ⟨9 * q ^ 3 * (a ^ 4 - 1), by rw [ha]; ring⟩
        · exact ⟨a ^ 3 * ((3 * q ^ 2 + 2 * q) * (a ^ 2 + 1)), by rw [ha]; ring⟩
        · exact ⟨a ^ 3 * ((3 * q ^ 2 + 4 * q + 1) * (a ^ 2 + 1)), by rw [ha]; ring⟩
      have h5 : (5 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
        set q := a / 5
        have hr : a = 5 * q ∨ a = 5 * q + 1 ∨ a = 5 * q + 2 ∨ a = 5 * q + 3 ∨ a = 5 * q + 4 := by omega
        rcases hr with ha | ha | ha | ha | ha
        · exact ⟨25 * q ^ 3 * (a ^ 4 - 1), by rw [ha]; ring⟩
        · exact ⟨a ^ 3 * (q * (a + 1) * (a ^ 2 + 1)), by rw [ha]; ring⟩
        · exact ⟨a ^ 3 * ((5 * q ^ 2 + 4 * q + 1) * (a ^ 2 - 1)), by rw [ha]; ring⟩
        · exact ⟨a ^ 3 * ((5 * q ^ 2 + 6 * q + 2) * (a ^ 2 - 1)), by rw [ha]; ring⟩
        · exact ⟨a ^ 3 * ((q + 1) * (a - 1) * (a ^ 2 + 1)), by rw [ha]; ring⟩
      have h8 : (8 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
        set q := a / 2
        have hr : a = 2 * q ∨ a = 2 * q + 1 := by omega
        rcases hr with ha | ha
        · exact ⟨q ^ 3 * (a ^ 4 - 1), by rw [ha]; ring⟩
        · exact ⟨a ^ 3 * (q * (q + 1) * (2 * q ^ 2 + 2 * q + 1)), by rw [ha]; ring⟩
      have h15 : (15 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
        simpa using (by decide : IsCoprime (3 : ℤ) 5).mul_dvd h3 h5
      simpa using (by decide : IsCoprime (15 : ℤ) 8).mul_dvd h15 h8
    obtain ⟨m, hm⟩ := hd120
    refine ⟨-m, ?_⟩
    rw [show 2 * 2 = 4 by rfl, hb4]
    have hq : (a : ℚ) ^ 3 * ((a : ℚ) ^ 4 - 1) = 120 * (m : ℚ) := by exact_mod_cast hm
    push_cast; linarith

end OMA.P_mo_456764

theorem OMA.solution : type_of% @OMA.S_mo_456764.main :=
  OMA.P_mo_456764.proof
