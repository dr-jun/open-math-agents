import OMAStatements.S_mo_187699

namespace OMA.P_mo_187699

private lemma proof (p : ℕ) (hp : Nat.Prime p) :
    (∀ d : ℕ, d ∣ p → d = 1 ∨ d = p) ∧
    (∀ a b : ℕ, a + p * b = p ↔ (a = p ∧ b = 0) ∨ (a = 0 ∧ b = 1)) := by
  refine ⟨fun d hd => (Nat.dvd_prime hp).mp hd, fun a b => ?_⟩
  constructor
  · intro h
    match b with
    | 0 => left; exact ⟨by omega, rfl⟩
    | 1 => right; exact ⟨by omega, rfl⟩
    | b + 2 => nlinarith [hp.pos]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

end OMA.P_mo_187699

theorem OMA.solution : type_of% @OMA.S_mo_187699.main :=
  OMA.P_mo_187699.proof
