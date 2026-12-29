import OMAStatements.S_mo_403399

namespace OMA.P_mo_403399

open OMA.S_mo_403399

private lemma indices_eq : indices = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by
  ext x; simp only [indices, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega

private lemma phi_vals :
    Nat.totient 1 = 1 ∧ Nat.totient 2 = 1 ∧ Nat.totient 3 = 2 ∧ Nat.totient 4 = 2 ∧
    Nat.totient 5 = 4 ∧ Nat.totient 6 = 2 ∧ Nat.totient 7 = 6 ∧ Nat.totient 8 = 4 ∧
    Nat.totient 9 = 6 ∧ Nat.totient 10 = 4 := by
  decide

private lemma div_vals :
    (Nat.divisors 1).card = 1 ∧ (Nat.divisors 2).card = 2 ∧ (Nat.divisors 3).card = 2 ∧
    (Nat.divisors 4).card = 3 ∧ (Nat.divisors 5).card = 2 ∧ (Nat.divisors 6).card = 4 ∧
    (Nat.divisors 7).card = 2 ∧ (Nat.divisors 8).card = 4 ∧ (Nat.divisors 9).card = 3 ∧
    (Nat.divisors 10).card = 4 := by
  decide

private lemma proof : (indices.image Nat.totient).card = 4 ∧
    (indices.image fun i => (Nat.totient i)^i).card = 9 ∧
    (indices.image fun i => (Nat.totient i)^(Nat.divisors i).card).card = 7 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := phi_vals
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := div_vals
  refine ⟨?_, ?_, ?_⟩
  · rw [indices_eq]
    simp only [Finset.image_insert, Finset.image_singleton, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
    decide
  · rw [indices_eq]
    simp only [Finset.image_insert, Finset.image_singleton, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
    decide
  · rw [indices_eq]
    simp only [Finset.image_insert, Finset.image_singleton, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10,
      d1, d2, d3, d4, d5, d6, d7, d8, d9, d10]
    decide

end OMA.P_mo_403399

theorem OMA.solution : type_of% @OMA.S_mo_403399.main :=
  OMA.P_mo_403399.proof
