import OMAStatements.S_mo_417212

namespace OMA.P_mo_417212

private lemma proof : ∀ n : ℕ, (∃ a b : ℕ, n = 2*a + 3*b) ↔ n ≠ 1 := by
  intro n
  constructor
  · rintro ⟨a, b, rfl⟩; omega
  · intro hne
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, 0, by omega⟩
    · have hk : 1 ≤ k := by omega
      exact ⟨k - 1, 1, by omega⟩

end OMA.P_mo_417212

theorem OMA.solution : type_of% @OMA.S_mo_417212.main :=
  OMA.P_mo_417212.proof
