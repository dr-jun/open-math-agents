import OMAStatements.S_mo_338173

namespace OMA.P_mo_338173

open OMA.S_mo_338173

private lemma P_eq_pow_sum (x y z : ℤ) : ∀ k : ℕ,
    P (x + y + z) (x * y + x * z + y * z) (x * y * z) k =
      x ^ (k + 1) + y ^ (k + 1) + z ^ (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [P]
    | 1 => simp [P]; ring
    | 2 => simp [P]; ring
    | m + 3 =>
      simp only [P]
      rw [ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
      ring

private lemma proof : ∀ x y z : ℤ, ∀ n : ℕ, 1 ≤ n →
    P (x + y + z) (x * y + x * z + y * z) (x * y * z) (n - 1) = x ^ n + y ^ n + z ^ n := by
  intro x y z n hn
  have := P_eq_pow_sum x y z (n - 1)
  rwa [Nat.sub_add_cancel hn] at this

end OMA.P_mo_338173

theorem OMA.solution : type_of% @OMA.S_mo_338173.main :=
  OMA.P_mo_338173.proof
