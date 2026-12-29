import OMAStatements.S_mo_58182

namespace OMA.P_mo_58182

private lemma proof (c : ℂ) (N M : ℕ) (hc : Complex.exp c ≠ 1) :
    (∑ k ∈ Finset.Ico N (N + M + 1), Complex.exp ((k : ℂ) * c)) =
      ((Complex.exp c) ^ (N + M + 1) - (Complex.exp c) ^ N) / (Complex.exp c - 1) := by
  have hterm : ∀ k : ℕ, Complex.exp ((k : ℂ) * c) = (Complex.exp c) ^ k := fun k => by
    rw [← Complex.exp_nat_mul]
  simp_rw [hterm]
  rw [Finset.sum_Ico_eq_sub _ (by omega : N ≤ N + M + 1)]
  rw [geom_sum_eq hc, geom_sum_eq hc]
  ring

end OMA.P_mo_58182

theorem OMA.solution : type_of% @OMA.S_mo_58182.main :=
  OMA.P_mo_58182.proof
