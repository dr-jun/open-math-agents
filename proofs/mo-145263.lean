import OMAStatements.S_mo_145263

namespace OMA.P_mo_145263

private lemma proof (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hgap : ∀ r : ℕ, p < r → r < q → ¬ r.Prime) :
    3 ≤ (p + q).primeFactorsList.length := by
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  let m := (p + q) / 2
  have heq : p + q = 2 * m := by omega
  have hm_gt : p < m := by omega
  have hm_lt : m < q := by omega
  have hm_np : ¬ m.Prime := hgap m hm_gt hm_lt
  have hm2 : 2 ≤ m := by omega
  have hm_len : 2 ≤ m.primeFactorsList.length := by
    by_contra hlt
    push_neg at hlt
    have h0 : m.primeFactorsList ≠ [] := fun h => by have hp := Nat.prod_primeFactorsList (by omega : m ≠ 0); rw [h, List.prod_nil] at hp; omega
    have h1 : m.primeFactorsList.length = 1 := by
      have := List.length_pos_of_ne_nil h0; omega
    obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp h1
    have hrp : r.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hr]; simp)
    have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
    rw [hr, List.prod_singleton] at hprod
    exact hm_np (hprod ▸ hrp)
  rw [heq]
  have hlen := (Nat.perm_primeFactorsList_mul (by norm_num : 2 ≠ 0) (by omega : m ≠ 0)).length_eq
  have h2l : (Nat.primeFactorsList 2).length = 1 := by simp [Nat.primeFactorsList_prime Nat.prime_two]
  rw [hlen, List.length_append, h2l]
  omega

end OMA.P_mo_145263

theorem OMA.solution : type_of% @OMA.S_mo_145263.main :=
  OMA.P_mo_145263.proof
