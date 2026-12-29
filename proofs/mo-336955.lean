import OMAStatements.S_mo_336955

namespace OMA.P_mo_336955

private lemma card_div (p k : ℕ) (hp : p.Prime) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

end OMA.P_mo_336955

theorem OMA.solution : type_of% @OMA.S_mo_336955.main :=
  OMA.P_mo_336955.card_div
