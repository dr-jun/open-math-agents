import OMAStatements.S_mo_57093

-- Problem: FLM-like construction of VOA for other simple groups
-- Source: https://mathoverflow.net/questions/57093
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open OMA.S_mo_57093

theorem OMA.solution : type_of% @OMA.S_mo_57093.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G grp z
    dsimp [InCent]
    rw [grp.one_mul, grp.mul_one]
  · intro G grp z
    rfl
  · intro G grp z a b ha hb
    dsimp [InCent] at ha hb ⊢
    rw [grp.mul_assoc, hb, ← grp.mul_assoc, ha, grp.mul_assoc]
  · intro n ordH
    dsimp [extOrder]
    rw [Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
