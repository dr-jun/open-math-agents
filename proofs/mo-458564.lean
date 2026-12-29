import OMAStatements.S_mo_458564

namespace OMA.P_mo_458564

private lemma proof : ∀ (R : Type*) [Ring R] [IsSemisimpleRing R] (I : Ideal R),
    ∃ e : R, e * e = e ∧ I = Ideal.span {e} := by
  intro R _ _ I
  obtain ⟨J, hIJ⟩ := ComplementedLattice.exists_isCompl I
  have h1 : (1 : R) ∈ I ⊔ J := by rw [hIJ.sup_eq_top]; trivial
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp h1
  have hfe : f * e = 0 := by
    have hI : f * e ∈ I := I.mul_mem_left f he
    have heq : f * e = f - f * f := by
      have he1 : e = 1 - f := eq_sub_of_add_eq hef
      rw [he1, mul_sub, mul_one]
    have hJ : f * e ∈ J := by
      rw [heq]
      exact J.sub_mem hf (J.mul_mem_left f hf)
    have hbot : f * e ∈ I ⊓ J := ⟨hI, hJ⟩
    rw [hIJ.inf_eq_bot] at hbot
    exact hbot
  refine ⟨e, ?_, ?_⟩
  · have hf1 : e = 1 - f := eq_sub_of_add_eq hef
    calc
      e * e = (1 - f) * e := by rw [hf1]
      _ = e - f * e := by rw [sub_mul, one_mul]
      _ = e := by rw [hfe, sub_zero]
  · refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem e I).mpr he)
    intro x hx
    have hxf : x * f = 0 := by
      have hJ : x * f ∈ J := J.mul_mem_left x hf
      have heq : x * f = x - x * e := by
        have hf1 : f = 1 - e := eq_sub_of_add_eq' hef
        rw [hf1, mul_sub, mul_one]
      have hI : x * f ∈ I := by
        rw [heq]
        exact I.sub_mem hx (I.mul_mem_left x he)
      have hbot : x * f ∈ I ⊓ J := ⟨hI, hJ⟩
      rw [hIJ.inf_eq_bot] at hbot
      exact hbot
    have hx_eq : x = x * e := by
      calc
        x = x * 1 := (mul_one x).symm
        _ = x * (e + f) := by rw [hef]
        _ = x * e + x * f := mul_add x e f
        _ = x * e := by rw [hxf, add_zero]
    rw [hx_eq]
    exact Submodule.mem_span_singleton.mpr ⟨x, rfl⟩

end OMA.P_mo_458564

theorem OMA.solution : type_of% @OMA.S_mo_458564.main :=
  OMA.P_mo_458564.proof
