import OMAStatements.S_mo_279555

namespace OMA.P_mo_279555

open OMA.S_mo_279555

private lemma proof : ∀ (K : Type*) [Field K],
    (∀ M : Matrix (Fin 2) (Fin 2) K, M * nilpotent K = nilpotent K * M ↔
      ∃! p : K × K, M = !![p.1, p.2; 0, p.1]) ∧
    (∀ v : Fin 2 → K, (nilpotent K).mulVec v = 0 ↔ ∃! a : K, v = ![a, 0]) ∧
    (∀ v : Fin 2 → K, Matrix.vecMul v (nilpotent K) = 0 ↔ ∃! a : K, v = ![0, a]) ∧
    (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M
    constructor
    · intro h
      have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0) h
      have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) h
      have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 1 0) h
      simp [Matrix.mul_apply, Fin.sum_univ_two, nilpotent] at h00 h01 h10
      refine ⟨(M 0 0, M 0 1), ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01]
      · rintro ⟨a, b⟩ hM
        have ea := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0) hM
        have eb := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) hM
        simp at ea eb
        exact Prod.ext ea.symm eb.symm
    · rintro ⟨⟨a, b⟩, rfl, _⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, nilpotent]
  · intro v
    constructor
    · intro h
      have h0 := congrFun h 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nilpotent] at h0
      refine ⟨v 0, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [h0]
      · intro a ha; have := congrFun ha 0; simpa using this.symm
    · rintro ⟨a, rfl, _⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nilpotent]
  · intro v
    constructor
    · intro h
      have h1 := congrFun h 1
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, nilpotent] at h1
      refine ⟨v 1, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [h1]
      · intro a ha; have := congrFun ha 1; simpa using this.symm
    · rintro ⟨a, rfl, _⟩
      ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, nilpotent]
  · simp [Matrix.det_fin_two]

end OMA.P_mo_279555

theorem OMA.solution : type_of% @OMA.S_mo_279555.main :=
  OMA.P_mo_279555.proof
