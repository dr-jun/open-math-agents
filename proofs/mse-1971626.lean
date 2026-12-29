import OMAStatements.S_mse_1971626

namespace OMA.P_mse_1971626

private lemma proof (n : ℕ) (hn : 0 < n) (huniq : ∀ m : ℕ, m.totient = n.totient → m = n) :
    4 ∣ n := by
  by_contra h4
  by_cases h2 : n % 2 = 1
  · have hodd : Odd n := Nat.odd_iff.mpr h2
    have hm := huniq (2 * n) (by
      rw [Nat.totient_mul (Nat.coprime_two_left.mpr hodd), Nat.totient_two, one_mul])
    omega
  · have hmod : n % 4 = 2 := by omega
    have hodd : Odd (n / 2) := Nat.odd_iff.mpr (by omega)
    have hmul : 2 * (n / 2) = n := by omega
    have hm := huniq (n / 2) (by
      conv_rhs => rw [← hmul]
      rw [Nat.totient_mul (Nat.coprime_two_left.mpr hodd), Nat.totient_two, one_mul])
    omega

end OMA.P_mse_1971626

theorem OMA.solution : type_of% @OMA.S_mse_1971626.main :=
  OMA.P_mse_1971626.proof
