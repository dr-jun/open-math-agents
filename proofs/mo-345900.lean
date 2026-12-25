import OMAStatements.S_mo_345900

theorem OMA.solution : type_of% @OMA.S_mo_345900.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F V W _ _ _ _ _ _ _ f hlt
    have hle : Module.finrank F (LinearMap.range f) ≤ Module.finrank F V :=
      LinearMap.finrank_range_le f
    have hnot_top : LinearMap.range f ≠ ⊤ := by
      intro ht
      have hfeq : Module.finrank F (LinearMap.range f) = Module.finrank F W := by
        rw [ht, finrank_top]
      omega
    have hnsurj : ¬ Function.Surjective f := fun hs =>
      hnot_top (LinearMap.range_eq_top.mpr hs)
    have hquot : Module.finrank F (W ⧸ LinearMap.range f) +
        Module.finrank F (LinearMap.range f) = Module.finrank F W :=
      Submodule.finrank_quotient_add_finrank (LinearMap.range f)
    exact ⟨hnsurj, hnot_top, by omega⟩
  · intro h0 h1 h2 heq
    exact ⟨by omega, fun a b => by omega⟩
  · intro G Q _ _ _ H ρ
    have hsub : (ρ.comp H.subtype).range ≤ ρ.range := by
      rintro q ⟨h, rfl⟩
      exact ⟨h.1, rfl⟩
    refine ⟨hsub, ?_⟩
    exact Subgroup.card_le_of_le hsub
