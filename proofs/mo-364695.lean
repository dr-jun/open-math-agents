import OMAStatements.S_mo_364695

open OMA.S_mo_364695

private lemma sum_nonneg_and_eq_zero {n : ℕ} (hn : 1 ≤ n) (e : List ℕ)
    (he : ∀ x ∈ e, 2 ≤ x ∧ x ∣ n) :
    0 ≤ (e.map (fun x : ℕ => (n : ℤ) - ((n / x : ℕ) : ℤ))).sum ∧
    ((e.map (fun x : ℕ => (n : ℤ) - ((n / x : ℕ) : ℤ))).sum = 0 ↔ e = []) := by
  induction e with
  | nil => simp
  | cons a t ih =>
    have ha := he a (by simp)
    have hlt : n / a < n := Nat.div_lt_self (by omega) (by omega)
    have hpos : 1 ≤ (n : ℤ) - ((n / a : ℕ) : ℤ) := by omega
    have hih := ih (fun x hx => he x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, reduceCtorEq, iff_false]
    exact ⟨by omega, by omega⟩

theorem main :
    ∀ (g n : ℕ) (e : List ℕ), 1 ≤ g → 1 ≤ n → (∀ x ∈ e, 2 ≤ x ∧ x ∣ n) →
      ((2 * (g : ℤ) - 2 = (n : ℤ) * (2 * (g : ℤ) - 2)
          + (e.map (fun x : ℕ => (n : ℤ) - ((n / x : ℕ) : ℤ))).sum) ↔
        (e = [] ∧ (g = 1 ∨ n = 1))) := by
  intro g n e hg hn he
  obtain ⟨hsum_nn, hsum_eq⟩ := sum_nonneg_and_eq_zero hn e he
  have hterm_nn : 0 ≤ ((n : ℤ) - 1) * (2 * (g : ℤ) - 2) :=
    Int.mul_nonneg (by omega) (by omega)
  constructor
  · intro heq
    have hmul_eq : ((n : ℤ) - 1) * (2 * (g : ℤ) - 2) =
        (n : ℤ) * (2 * (g : ℤ) - 2) - (2 * (g : ℤ) - 2) := by
      rw [Int.sub_mul, Int.one_mul]
    have hzero : ((n : ℤ) - 1) * (2 * (g : ℤ) - 2) +
        (e.map (fun x : ℕ => (n : ℤ) - ((n / x : ℕ) : ℤ))).sum = 0 := by omega
    have h1 : ((n : ℤ) - 1) * (2 * (g : ℤ) - 2) = 0 := by omega
    have h2 : (e.map (fun x : ℕ => (n : ℤ) - ((n / x : ℕ) : ℤ))).sum = 0 := by omega
    refine ⟨hsum_eq.mp h2, ?_⟩
    rcases Int.mul_eq_zero.mp h1 with h | h
    · right; omega
    · left; omega
  · rintro ⟨rfl, rfl | rfl⟩ <;> simp
