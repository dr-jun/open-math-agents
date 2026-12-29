import OMAStatements.S_mo_107981

namespace OMA.P_mo_107981

private lemma proof (p q s : ℝ) (hqs : 0 < q * s) (hd : 0 ≤ 1 - 4 * p * q * s ^ 2) :
    let d := Real.sqrt (1 - 4 * p * q * s ^ 2)
    let lo := (1 - d) / (2 * q * s)
    let hi := (1 + d) / (2 * q * s)
    lo = p * s + q * s * lo ^ 2 ∧ hi = p * s + q * s * hi ^ 2 ∧ lo ≤ hi := by
  dsimp only
  have hsq : Real.sqrt (1 - 4 * p * q * s ^ 2) ^ 2 = 1 - 4 * p * q * s ^ 2 := Real.sq_sqrt hd
  have hne : q * s ≠ 0 := ne_of_gt hqs
  have hq : q ≠ 0 := left_ne_zero_of_mul hne
  have hs : s ≠ 0 := right_ne_zero_of_mul hne
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hq, hs]; nlinarith [hsq]
  · field_simp [hq, hs]; nlinarith [hsq]
  · apply div_le_div_of_nonneg_right _ (by linarith)
    linarith [Real.sqrt_nonneg (1 - 4 * p * q * s ^ 2)]

end OMA.P_mo_107981

theorem OMA.solution : type_of% @OMA.S_mo_107981.main :=
  OMA.P_mo_107981.proof
