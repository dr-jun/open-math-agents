import OMAStatements.S_mo_130105

namespace OMA.P_mo_130105

private lemma proof (n : ℕ) (x y : Fin n → ℤ)
    (h : ∃ j : Fin n, (x j = y j + 1 ∨ y j = x j + 1) ∧ ∀ i ≠ j, x i = y i) :
    (∑ i : Fin n, x i) % 2 ≠ (∑ i : Fin n, y i) % 2 := by
  obtain ⟨j, hj, heq⟩ := h
  have hsum : ∑ i : Fin n, x i - ∑ i : Fin n, y i = x j - y j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single j (fun i _ hij => by rw [heq i hij, sub_self]) (fun h => absurd (Finset.mem_univ j) h)
  rcases hj with hj | hj <;> omega

end OMA.P_mo_130105

theorem OMA.solution : type_of% @OMA.S_mo_130105.main :=
  OMA.P_mo_130105.proof
