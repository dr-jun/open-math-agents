import OMAStatements.S_mo_429383

open OMA.S_mo_429383

theorem OMA.solution : type_of% @OMA.S_mo_429383.main := by
  intro cv hcv
  have h1 : ∀ (R : Type) [CommRing R] (a b : ℕ),
      cv R (Pi.single a 1) (Pi.single b 1) = ((a + b).choose a) • Pi.single (a + b) 1 := by
    intro R _ a b
    ext n
    rw [hcv]
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.single_apply]
    by_cases hn : n = a + b
    · subst hn
      rw [if_pos rfl, mul_one, Finset.sum_eq_single a]
      · simp
      · intro k _ hka
        simp [hka]
      · intro ha; exact absurd (Finset.mem_range.mpr (by omega)) ha
    · rw [if_neg hn, mul_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hka : k = a
      · subst hka
        have hnb : n - k ≠ b := by omega
        simp [hnb]
      · simp [hka]
  have hlin : ∀ (R : Type) [CommRing R] (f g : ℕ → R) (r : R),
      cv R f (r • g) = r • cv R f g := by
    intro R _ f g r
    ext n
    simp only [hcv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hiter : ∀ (R : Type) [CommRing R] (n : ℕ),
      (cv R (Pi.single 1 1))^[n] (Pi.single 0 1) = (n.factorial : R) • Pi.single n 1 := by
    intro R _ n
    induction n with
    | zero =>
      ext m
      simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one,
        Pi.smul_apply, smul_eq_mul, one_mul]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hlin, h1]
      have hc : (1 + n).choose 1 = n + 1 := Nat.choose_one_right (1 + n) |>.trans (by omega)
      rw [hc]
      ext m
      simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_comm 1 n, Nat.factorial_succ]
      push_cast
      ring
  refine ⟨h1, ?_, ?_⟩
  · intro R _ n m
    rw [hiter]
    simp [Pi.single_apply]
  · intro n hn c heq
    have hm := congrFun heq n
    rw [hiter] at hm
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hm
    have hfac : 2 ≤ n.factorial := by
      have : Nat.factorial 2 ≤ n.factorial := Nat.factorial_le hn
      norm_num at this
      exact this
    have hdvd : (n.factorial : ℤ) ∣ 1 := ⟨c, by linarith⟩
    have hle : (n.factorial : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
    omega
