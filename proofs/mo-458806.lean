import OMAStatements.S_mo_458806

namespace OMA.P_mo_458806

private lemma proof : ∀ z : ℤ,
    (∀ p : ℕ, Nat.Prime p → ¬ (p : ℤ) ∣ z) ↔ z = 1 ∨ z = -1 := by
  intro z
  constructor
  · intro h
    by_cases h1 : z.natAbs = 1
    · exact Int.natAbs_eq_iff.mp h1
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
      exfalso
      exact h p hp (Int.ofNat_dvd_left.mpr hpd)
  · rintro (rfl | rfl) p hp h
    · have hp1 : p ∣ 1 := by exact_mod_cast h
      exact hp.not_dvd_one hp1
    · have hp1 : p ∣ 1 := by
        have h' : (p : ℤ) ∣ 1 := dvd_neg.mp h
        exact_mod_cast h'
      exact hp.not_dvd_one hp1

end OMA.P_mo_458806

theorem OMA.solution : type_of% @OMA.S_mo_458806.main :=
  OMA.P_mo_458806.proof
