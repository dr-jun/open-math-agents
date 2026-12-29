import OMAStatements.S_mo_202874

namespace OMA.P_mo_202874

private lemma norm_eq_one_of_diag_unitary {N : ℕ} (a : Fin N → ℂ)
    (ha : Matrix.diagonal a ∈ Matrix.unitaryGroup (Fin N) ℂ) (i : Fin N) :
    ‖a i‖ = 1 := by
  have hmul : star (Matrix.diagonal a) * Matrix.diagonal a = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp ha)
  have hii := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) hmul
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at hii
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply] at hii
  have hnorm_mul : ‖star (a i) * a i‖ = 1 := by rw [hii, norm_one]
  rw [norm_mul, norm_star] at hnorm_mul
  have hsq : ‖a i‖ ^ 2 = 1 ^ 2 := by nlinarith
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp hsq

private lemma proof : ∀ (N : ℕ) (a b : Fin N → ℂ) (U : Matrix (Fin N) (Fin N) ℂ),
    U ∈ Matrix.unitaryGroup (Fin N) ℂ →
    Matrix.diagonal a ∈ Matrix.unitaryGroup (Fin N) ℂ →
    Matrix.diagonal b ∈ Matrix.unitaryGroup (Fin N) ℂ →
    (Matrix.diagonal a * U * Matrix.diagonal b ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
    ∀ i j, ‖(Matrix.diagonal a * U * Matrix.diagonal b) i j‖ = ‖U i j‖ := by
  intro N a b U hU ha hb
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ ha hU) hb, fun i j => ?_⟩
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, norm_mul]
  rw [norm_eq_one_of_diag_unitary a ha i, norm_eq_one_of_diag_unitary b hb j]
  ring

end OMA.P_mo_202874

theorem OMA.solution : type_of% @OMA.S_mo_202874.main :=
  OMA.P_mo_202874.proof
