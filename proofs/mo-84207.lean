import OMAStatements.S_mo_84207

namespace OMA.P_mo_84207

private def oddPart (x : ℕ) : ℕ := x / 2 ^ (Nat.factorization x 2)

private lemma oddPart_props (x : ℕ) (hx : 0 < x) :
    0 < oddPart x ∧ oddPart x ≤ x ∧ oddPart x % 2 = 1 ∧
    x = 2 ^ (Nat.factorization x 2) * oddPart x := by
  have hdvd : 2 ^ (Nat.factorization x 2) ∣ x := Nat.ordProj_dvd x 2
  have heq : 2 ^ (Nat.factorization x 2) * oddPart x = x := Nat.mul_div_cancel' hdvd
  have hpos : 0 < oddPart x := by
    by_contra h0
    have hz : oddPart x = 0 := by omega
    rw [hz, mul_zero] at heq; omega
  have hle : oddPart x ≤ x := Nat.div_le_self _ _
  have hndvd : ¬ 2 ∣ oddPart x := by
    intro h2
    have hpow_dvd : 2 ^ (Nat.factorization x 2 + 1) ∣ x := by
      rw [pow_succ]
      conv_rhs => rw [← heq]
      exact mul_dvd_mul_left _ h2
    have hle_val := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hpow_dvd
    omega
  exact ⟨hpos, hle, by omega, heq.symm⟩

private lemma proof (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 n)
    (hcard : (n + 1) / 2 < S.card) : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ∣ b := by
  let odds : Finset ℕ := (Finset.Icc 1 n).filter (fun m => m % 2 = 1)
  have hmaps : ∀ x ∈ S, oddPart x ∈ odds := by
    intro x hx
    have hmem := Finset.mem_Icc.mp (hS hx)
    have ⟨hpos, hle, hodd, _⟩ := oddPart_props x (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, le_trans hle hmem.2⟩, hodd⟩
  have hodds_card : odds.card ≤ (n + 1) / 2 := by
    have hinj : odds.card ≤ (Finset.range ((n + 1) / 2)).card := by
      apply Finset.card_le_card_of_injOn (fun m => (m - 1) / 2)
      · intro m hm
        have hm' := Finset.mem_filter.mp hm
        have hI := Finset.mem_Icc.mp hm'.1
        exact Finset.mem_range.mpr (by dsimp only; omega)
      · intro m1 hm1 m2 hm2 heq
        dsimp only at heq
        have o1 := (Finset.mem_filter.mp hm1).2
        have o2 := (Finset.mem_filter.mp hm2).2
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).1
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).1
        omega
    simpa using hinj
  obtain ⟨a, ha, b, hb, hab, heq_odd⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (lt_of_le_of_lt hodds_card hcard) hmaps
  have hax := (oddPart_props a (by have := (Finset.mem_Icc.mp (hS ha)).1; omega)).2.2.2
  have hbx := (oddPart_props b (by have := (Finset.mem_Icc.mp (hS hb)).1; omega)).2.2.2
  by_cases hle : Nat.factorization a 2 ≤ Nat.factorization b 2
  · refine ⟨a, ha, b, hb, hab, ?_⟩
    rw [hax, hbx, heq_odd]
    exact mul_dvd_mul_right (Nat.pow_dvd_pow 2 hle) _
  · refine ⟨b, hb, a, ha, hab.symm, ?_⟩
    rw [hax, hbx, heq_odd]
    exact mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) _

end OMA.P_mo_84207

theorem OMA.solution : type_of% @OMA.S_mo_84207.main :=
  OMA.P_mo_84207.proof
