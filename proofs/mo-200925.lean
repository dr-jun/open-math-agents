import OMAStatements.S_mo_200925

namespace OMA.P_mo_200925

private lemma sum_sq (n : ℕ) (a : Fin n → Fin n → ℝ) (hn : 0 < n)
    (ha : ∀ i j, (a i j) ^ 2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, (a i j / Real.sqrt n) ^ 2) = n := by
  have hpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ i j : Fin n, (a i j / Real.sqrt n) ^ 2 = (n : ℝ)⁻¹ := by
    intro i j
    rw [div_pow, ha i j, Real.sq_sqrt (Nat.cast_nonneg n), one_div]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hpos]

end OMA.P_mo_200925

theorem OMA.solution : type_of% @OMA.S_mo_200925.main :=
  OMA.P_mo_200925.sum_sq
