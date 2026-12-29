import OMAStatements.S_mo_379877

namespace OMA.P_mo_379877

open OMA.S_mo_379877

private lemma proof : ∀ p q : ℕ, p.Prime → q.Prime → ∃ a b : ℤ,
    allowed a ∧ allowed b ∧ b ≠ 0 ∧
    (a : ℂ) * ((p : ℂ) / q) + (b : ℂ) * ((p : ℂ) / q) ^ 2 = 0 := by
  intro p q hp hq
  refine ⟨-(p : ℤ), (q : ℤ), Or.inr ⟨p, hp, Or.inr rfl⟩, Or.inr ⟨q, hq, Or.inl rfl⟩, ?_, ?_⟩
  · exact_mod_cast hq.ne_zero
  · have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
    push_cast
    field_simp [hqne]
    ring

end OMA.P_mo_379877

theorem OMA.solution : type_of% @OMA.S_mo_379877.main :=
  OMA.P_mo_379877.proof
