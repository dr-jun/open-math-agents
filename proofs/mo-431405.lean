import OMAStatements.S_mo_431405

namespace OMA.P_mo_431405

private lemma proof :
    ((3 : ℚ) ^ 2 - (2 : ℚ) ^ 3 = 1 ∧ (-3 : ℚ) ^ 2 - (2 : ℚ) ^ 3 = 1) ∧
    (∀ a b : ℕ, 1 < a → 1 < b → (1 : ℚ) ^ a - (0 : ℚ) ^ b = 1) ∧
    (∀ a b : ℕ, 1 < a → 1 < b → Odd b → (0 : ℚ) ^ a - (-1 : ℚ) ^ b = 1) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro a b _ hb
    rw [one_pow, zero_pow (by omega), sub_zero]
  · intro a b ha _ hb
    rw [zero_pow (by omega), hb.neg_one_pow]
    norm_num

end OMA.P_mo_431405

theorem OMA.solution : type_of% @OMA.S_mo_431405.main :=
  OMA.P_mo_431405.proof
