import OMAStatements.S_mo_182948

namespace OMA.P_mo_182948

private lemma proof (n : ℕ) (f : ℕ → Bool)
    (ht : ∃ i ≤ n, f i = true) (hf : ∃ j ≤ n, f j = false) :
    ∃ k < n, f k ≠ f (k + 1) := by
  by_contra hall
  push_neg at hall
  have hconst : ∀ k ≤ n, f k = f 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← hall k (by omega), ih (by omega)]
  rcases ht with ⟨i, hi, hfi⟩
  rcases hf with ⟨j, hj, hfj⟩
  rw [hconst i hi] at hfi
  rw [hconst j hj] at hfj
  rw [hfi] at hfj
  exact Bool.noConfusion hfj

end OMA.P_mo_182948

theorem OMA.solution : type_of% @OMA.S_mo_182948.main :=
  OMA.P_mo_182948.proof
