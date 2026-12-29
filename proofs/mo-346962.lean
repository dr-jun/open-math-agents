import OMAStatements.S_mo_346962

namespace OMA.P_mo_346962

open OMA.S_mo_346962

private lemma proof : ∀ P Q S : Matrix (Fin 2) (Fin 2) ℝ,
    P * Q = 1 → Q * P = 1 → S.transpose = S → S = Q * T * P → False := by
  intro P Q S hPQ hQP hSym hEq
  have htr : S.trace = T.trace := by
    rw [hEq, Matrix.trace_mul_comm (Q * T) P, ← Matrix.mul_assoc, hPQ, one_mul]
  have hdet : S.det = T.det := by
    rw [hEq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQP,
      Matrix.det_one, one_mul]
  have hTtr : T.trace = 0 := by simp [T, Matrix.trace_fin_two]
  have hTdet : T.det = 1 := by simp [T, Matrix.det_fin_two]
  have hS01 : S 1 0 = S 0 1 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hSym
    simpa [Matrix.transpose_apply] using this
  have hStr : S 0 0 + S 1 1 = 0 := by
    have := htr.trans hTtr
    simpa [Matrix.trace_fin_two] using this
  have hSdet : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by
    have := hdet.trans hTdet
    simpa [Matrix.det_fin_two] using this
  rw [hS01] at hSdet
  have h11 : S 1 1 = -S 0 0 := by linarith
  rw [h11] at hSdet
  nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]

end OMA.P_mo_346962

theorem OMA.solution : type_of% @OMA.S_mo_346962.main :=
  OMA.P_mo_346962.proof
