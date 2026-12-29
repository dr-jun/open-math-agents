import OMAStatements.S_mo_270860

namespace OMA.P_mo_270860

private lemma proof (a b : ℝ) (ha : a ≠ 0) (lam : ℂ) (hlam : lam ^ 2 = -(a : ℂ) * b) :
    let v : Fin 2 → ℂ := ![Complex.I * a, lam]
    v ≠ 0 ∧ (OMA.S_mo_270860.M a b).mulVec v = lam • v := by
  dsimp only
  constructor
  · intro h
    have h0 := congr_fun h 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
    have : (a : ℂ) = 0 := (mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
    exact ha (Complex.ofReal_eq_zero.mp this)
  · ext i
    fin_cases i
    · simp [OMA.S_mo_270860.M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [OMA.S_mo_270860.M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -hlam + (a : ℂ) * b * Complex.I_sq

end OMA.P_mo_270860

theorem OMA.solution : type_of% @OMA.S_mo_270860.main :=
  OMA.P_mo_270860.proof
