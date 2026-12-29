import OMAStatements.S_mo_193485

namespace OMA.P_mo_193485

private lemma cover_one :
    (∀ c r : ℝ, r < 1 / 2 → ¬ (|0 - c| < r ∧ |1 - c| < r)) ∧
    (∀ r : ℝ, 0 < r → ∃ c₀ c₁ : ℝ, |0 - c₀| < r ∧ |1 - c₁| < r) := by
  refine ⟨fun c r hr ⟨h0, h1⟩ => ?_, fun r hr => ⟨0, 1, by simpa using hr, by simpa using hr⟩⟩
  rw [zero_sub, abs_neg] at h0
  have htri : (1 : ℝ) ≤ |c| + |1 - c| := by
    calc (1 : ℝ) = |c + (1 - c)| := by norm_num
      _ ≤ |c| + |1 - c| := abs_add_le _ _
  linarith

end OMA.P_mo_193485

theorem OMA.solution : type_of% @OMA.S_mo_193485.main :=
  OMA.P_mo_193485.cover_one
