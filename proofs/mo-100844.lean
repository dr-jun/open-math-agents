import OMAStatements.S_mo_100844

namespace OMA.P_mo_100844

private lemma proof (a b c d e f t : ℤ) :
    let B : Matrix (Fin 4) (Fin 4) ℤ := Matrix.transvection 0 1 t
    B.det = 1 ∧
      OMA.S_mo_100844.pf (B * OMA.S_mo_100844.skew a b c d e f * B.transpose) =
        OMA.S_mo_100844.pf (OMA.S_mo_100844.skew a b c d e f) := by
  dsimp only
  refine ⟨Matrix.det_transvection_of_ne 0 1 (by decide) t, ?_⟩
  unfold OMA.S_mo_100844.pf OMA.S_mo_100844.skew
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    Matrix.transvection, Matrix.one_apply, Matrix.single_apply]
  ring

end OMA.P_mo_100844

theorem OMA.solution : type_of% @OMA.S_mo_100844.main :=
  OMA.P_mo_100844.proof
