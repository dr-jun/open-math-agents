import OMAStatements.S_mo_321862

namespace OMA.P_mo_321862

private lemma proof : (∀ n ∈ Finset.Icc 1 40, Nat.Prime (n ^ 2 - n + 41)) ∧
    Set.InjOn (fun n : ℕ => n ^ 2 - n + 41) (Set.Icc 1 40) := by
  constructor
  · intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    interval_cases n <;> norm_num
  · intro a ha b hb heq
    obtain ⟨ha1, ha2⟩ := Set.mem_Icc.mp ha
    obtain ⟨hb1, hb2⟩ := Set.mem_Icc.mp hb
    have h1 : a ≤ a ^ 2 := by nlinarith
    have h2 : b ≤ b ^ 2 := by nlinarith
    have hsub : a ^ 2 - a = b ^ 2 - b := by dsimp only at heq; omega
    have hz : (a : ℤ) ^ 2 - (a : ℤ) = (b : ℤ) ^ 2 - (b : ℤ) := by
      have := congrArg (fun k : ℕ => (k : ℤ)) hsub
      rwa [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_pow] at this
    have hfac : ((a : ℤ) - b) * ((a : ℤ) + b - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> omega

end OMA.P_mo_321862

theorem OMA.solution : type_of% @OMA.S_mo_321862.main :=
  OMA.P_mo_321862.proof
