import OMAStatements.S_mo_172405

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_172405.main := by
  intro G _ A a ha
  refine Set.mem_mul.mpr ⟨a * a⁻¹, ?_, a, ha, by simp⟩
  exact Set.mem_mul.mpr ⟨a, ha, a⁻¹, Set.inv_mem_inv.mpr ha, rfl⟩
