import OMAStatements.S_mo_106892

namespace OMA.P_mo_106892

private lemma proof (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    (b < c ↔ a < c ∧ a < d ∧ b < c ∧ b < d) := by
  constructor
  · intro hbc
    exact ⟨by linarith, by linarith, hbc, by linarith⟩
  · rintro ⟨_, _, hbc, _⟩
    exact hbc

end OMA.P_mo_106892

theorem OMA.solution : type_of% @OMA.S_mo_106892.main :=
  OMA.P_mo_106892.proof
