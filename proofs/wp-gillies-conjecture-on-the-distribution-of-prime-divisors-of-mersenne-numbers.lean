import OMAStatements.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers

namespace OMA.P_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers

private lemma proof (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hdvd : q ∣ mersenne p) : 2 * p ∣ q - 1 ∧ 2 * p + 1 ≤ q := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    intro h; subst h
    have hev : 2 ∣ 2 ^ p - 1 := hdvd
    have hpow : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    have hge : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
    omega
  have hmod : (2 : ZMod q) ^ p = 1 := by
    have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hge : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hord_dvd : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one hmod
  have hord_ne1 : orderOf (2 : ZMod q) ≠ 1 := by
    intro h1
    rw [orderOf_eq_one_iff] at h1
    have hsub : ((1 : ℕ) : ZMod q) = 0 := by
      have h' : (2 : ZMod q) - 1 = 0 := sub_eq_zero.mpr h1
      rw [Nat.cast_one]
      simpa [show (2 : ZMod q) - 1 = 1 by norm_num] using h'
    have := (ZMod.natCast_eq_zero_iff 1 q).mp hsub
    exact hq.not_dvd_one this
  have hord_eq : orderOf (2 : ZMod q) = p :=
    (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) this
    have := hq.two_le
    exact hq2 (by omega)
  have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hp_dvd : p ∣ q - 1 := by rw [← hord_eq]; exact orderOf_dvd_of_pow_eq_one hflt
  have h2_dvd : 2 ∣ q - 1 := by
    have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
    omega
  have hcop : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h => hp2 ((hp.eq_one_or_self_of_dvd 2 h).resolve_left (by norm_num) |> fun he => by omega)
  have h2p : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  have hpos : 0 < q - 1 := by have := hq.two_le; omega
  have hle : 2 * p ≤ q - 1 := Nat.le_of_dvd hpos h2p
  exact ⟨h2p, by omega⟩

end OMA.P_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers

theorem OMA.solution : type_of% @OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers.main :=
  OMA.P_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers.proof
