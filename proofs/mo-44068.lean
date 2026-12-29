import OMAStatements.S_mo_44068

namespace OMA.P_mo_44068

private lemma fib_mat (n : ℕ) :
    let M : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0]
    (M ^ n) 0 0 = Nat.fib (n + 1) ∧ (M ^ n) 0 1 = Nat.fib n ∧
    (M ^ n) 1 0 = Nat.fib n ∧ (M ^ n) 1 1 = (if n = 0 then 1 else Nat.fib (n - 1)) := by
  dsimp only
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    rcases ih with ⟨h00, h01, h10, h11⟩
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Nat.fib (k + 1) * 1 + Nat.fib k * 1 = Nat.fib (k + 2)
      rw [mul_one, mul_one, add_comm]; exact Nat.fib_add_two.symm
    · change Nat.fib (k + 1) * 1 + Nat.fib k * 0 = Nat.fib (k + 1)
      ring
    · change Nat.fib k * 1 + (if k = 0 then 1 else Nat.fib (k - 1)) * 1 = Nat.fib (k + 1)
      cases k with
      | zero => norm_num
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          mul_one]
        rw [add_comm]; exact Nat.fib_add_two.symm
    · change Nat.fib k * 1 + (if k = 0 then 1 else Nat.fib (k - 1)) * 0 = Nat.fib k
      ring

private lemma proof :
    let M : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0]
    (M ^ 1) 0 0 = 1 ∧ (M ^ 2) 0 0 = 2 ∧
      ∀ n : ℕ, 1 ≤ n → (M ^ (n + 2)) 0 0 = (M ^ (n + 1)) 0 0 + (M ^ n) 0 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [(fib_mat 1).1]; norm_num
  · rw [(fib_mat 2).1]; norm_num
  · intro n _
    rw [(fib_mat (n + 2)).1, (fib_mat (n + 1)).1, (fib_mat n).1, Nat.fib_add_two]
    ring

end OMA.P_mo_44068

theorem OMA.solution : type_of% @OMA.S_mo_44068.main :=
  OMA.P_mo_44068.proof
