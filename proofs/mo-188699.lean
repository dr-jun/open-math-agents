import OMAStatements.S_mo_188699

namespace OMA.P_mo_188699

private lemma not_surj (G : Type*) [CommGroup G] (f : G →* Equiv.Perm (Fin 3)) :
    ¬ Function.Surjective f := by
  intro hf
  obtain ⟨a, ha⟩ := hf (Equiv.swap (0 : Fin 3) 1)
  obtain ⟨b, hb⟩ := hf (Equiv.swap (1 : Fin 3) 2)
  have hc : f (a * b) = f (b * a) := by rw [mul_comm]
  rw [map_mul, map_mul, ha, hb] at hc
  have := congr_arg (fun σ : Equiv.Perm (Fin 3) => σ 0) hc
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at this

end OMA.P_mo_188699

theorem OMA.solution : type_of% @OMA.S_mo_188699.main :=
  fun G _ f => OMA.P_mo_188699.not_surj G f
