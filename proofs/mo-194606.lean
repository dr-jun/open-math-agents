import OMAStatements.S_mo_194606

namespace OMA.P_mo_194606

private lemma nth_prime_12 : Nat.nth Nat.Prime 12 = 41 := by
  have hprimes : (Finset.filter Nat.Prime (Finset.range 41)).card = 12 := by
    have hset : Finset.filter Nat.Prime (Finset.range 41) =
        {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hlt, hp⟩
        interval_cases n
        all_goals first | (simp; done) | (exfalso; norm_num at hp)
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
          exact ⟨by omega, by decide⟩
    rw [hset]; decide
  have hcnt : Nat.count Nat.Prime 41 = 12 := by
    rw [Nat.count_eq_card_filter_range]; exact hprimes
  rw [← hcnt]
  exact Nat.nth_count (by decide : Nat.Prime 41)

private lemma primorial_41 : primorial 41 = 304250263527210 := by
  unfold primorial
  have hset : Finset.filter Nat.Prime (Finset.range 42) =
      {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hp⟩
      interval_cases n
      all_goals first | (simp; done) | (exfalso; norm_num at hp)
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        exact ⟨by omega, by decide⟩
  rw [hset]
  norm_num

private lemma disproof : ¬ (∀ n : ℕ, 4 ≤ n → primorial (Nat.nth Nat.Prime (n - 1)) ≤ n ^ n) := by
  intro h
  have h13 := h 13 (by omega)
  change primorial (Nat.nth Nat.Prime 12) ≤ 13 ^ 13 at h13
  rw [nth_prime_12, primorial_41] at h13
  norm_num at h13

end OMA.P_mo_194606

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194606.main) :=
  OMA.P_mo_194606.disproof
