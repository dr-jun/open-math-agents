import OMAStatements.S_mo_149397

namespace OMA.P_mo_149397

private lemma proof : ∀ n : ℕ, 0 < n → ∀ X : Fin n → ℝ, ∀ t : ℝ,
    t ≤ (∑ i, X i) / n → ∃ i, t ≤ X i := by
  intro n hn X t ht
  by_contra h
  push Not at h
  have hsum_lt : ∑ i : Fin n, X i < ∑ _i : Fin n, t := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  have hconst : ∑ _i : Fin n, t = (n : ℝ) * t := by simp
  rw [hconst] at hsum_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hge : (n : ℝ) * t ≤ ∑ i : Fin n, X i := by
    rwa [le_div_iff₀ hn_pos, mul_comm] at ht
  linarith

end OMA.P_mo_149397

theorem OMA.solution : type_of% @OMA.S_mo_149397.main :=
  OMA.P_mo_149397.proof
