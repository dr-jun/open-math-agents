import OMAStatements.S_mo_297439

namespace OMA.P_mo_297439

private lemma proof (z w : ℂ) :
    (Complex.normSq z - Complex.normSq w) ^ 2 +
      (2 * (z * star w).re) ^ 2 + (2 * (z * star w).im) ^ 2 =
      (Complex.normSq z + Complex.normSq w) ^ 2 := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

end OMA.P_mo_297439

theorem OMA.solution : type_of% @OMA.S_mo_297439.main :=
  OMA.P_mo_297439.proof
