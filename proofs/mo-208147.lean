import OMAStatements.S_mo_208147

namespace OMA.P_mo_208147

private lemma bezout_iff (a b : ℤ) (n : ℕ) :
    (∃ x y : ℤ, a * x + b * y = n) ↔ a.gcd b ∣ n := by
  constructor
  · rintro ⟨x, y, hxy⟩
    have hd : (a.gcd b : ℤ) ∣ (n : ℤ) := by
      rw [← hxy]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) x)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) y)
    exact_mod_cast hd
  · rintro ⟨k, hk⟩
    refine ⟨Int.gcdA a b * (k : ℤ), Int.gcdB a b * (k : ℤ), ?_⟩
    have hg := Int.gcd_eq_gcd_ab a b
    have hkn : (n : ℤ) = (a.gcd b : ℤ) * (k : ℤ) := by exact_mod_cast hk
    rw [hkn, hg]
    ring

end OMA.P_mo_208147

theorem OMA.solution : type_of% @OMA.S_mo_208147.main :=
  OMA.P_mo_208147.bezout_iff
