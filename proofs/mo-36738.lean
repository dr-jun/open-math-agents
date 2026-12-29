import OMAStatements.S_mo_36738

namespace OMA.P_mo_36738

private lemma almost_prime_iff (n : ℕ) (hn : 2 ≤ n) :
    (n.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a * b) ↔
      (n / n.minFac = 1 ∨ (n / n.minFac).Prime) := by
  have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hdvd
  constructor
  · rintro (hp | ⟨a, b, ha, hb, rfl⟩)
    · left
      rw [hp.minFac_eq, Nat.div_self hp.pos]
    · right
      have hmab : (a * b).minFac.Prime := Nat.minFac_prime (by nlinarith [ha.two_le, hb.two_le])
      rcases hmab.dvd_mul.mp (Nat.minFac_dvd (a * b)) with hda | hdb
      · have heq : (a * b).minFac = a :=
          ((Nat.dvd_prime ha).mp hda).resolve_left hmab.ne_one
        rw [heq, Nat.mul_div_cancel_left b ha.pos]
        exact hb
      · have heq : (a * b).minFac = b :=
          ((Nat.dvd_prime hb).mp hdb).resolve_left hmab.ne_one
        rw [heq, Nat.mul_div_cancel a hb.pos]
        exact ha
  · rintro (h1 | hq)
    · left
      have heq : n.minFac = n := by calc n.minFac = n.minFac * 1 := (mul_one _).symm
        _ = n.minFac * (n / n.minFac) := by rw [h1]
        _ = n := hmul
      rwa [← heq]
    · right
      exact ⟨n.minFac, n / n.minFac, hmp, hq, hmul.symm⟩

end OMA.P_mo_36738

theorem OMA.solution : type_of% @OMA.S_mo_36738.main :=
  OMA.P_mo_36738.almost_prime_iff
