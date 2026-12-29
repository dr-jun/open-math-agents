import OMAStatements.S_mo_437752

namespace OMA.P_mo_437752

private lemma prime_lt21 (n : ℕ) (hn : n < 21) (hp : Nat.Prime n) :
    n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 17 ∨ n = 19 := by
  interval_cases n
  all_goals first | (norm_num; done) | (exfalso; norm_num at hp)

private lemma proof : ((Finset.range 21).product (Finset.range 21) |>.filter
    (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 ≤ pq.2 ∧
      Nat.Prime (2 * pq.1 * pq.2 - 1) ∧ Nat.Prime (2 * pq.1 * pq.2 + 1))).card = 5 := by
  have heq : ((Finset.range 21).product (Finset.range 21) |>.filter
    (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 ≤ pq.2 ∧
      Nat.Prime (2 * pq.1 * pq.2 - 1) ∧ Nat.Prime (2 * pq.1 * pq.2 + 1))) =
      {(2, 3), (3, 3), (3, 5), (3, 7), (3, 17)} := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hp21, hq21⟩, hp, hq, hle, hm, hpl⟩
      rcases prime_lt21 p hp21 hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases prime_lt21 q hq21 hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (first | (norm_num at hle; done) | (norm_num at hm; done) | (norm_num at hpl; done) | (norm_num; done) | (exfalso; norm_num at hle; exact hle) | (exfalso; norm_num at hm; exact hm) | (exfalso; norm_num at hpl; exact hpl))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  rw [heq]
  decide

end OMA.P_mo_437752

theorem OMA.solution : type_of% @OMA.S_mo_437752.main :=
  OMA.P_mo_437752.proof
