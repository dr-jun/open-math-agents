import OMAStatements.S_mo_431996

namespace OMA.P_mo_431996

private lemma proof : ∀ (n : ℕ) (a b c : Fin n → ℝ) (s : ℝ),
    (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ c i) → (∀ i, a i + b i = 1) →
    0 < s → s < 1 →
    ∑ i, (c i * a i * c i) ^ (1 + s) * b i ≤
      ∑ i, (c i * b i * c i) ^ s * (c i * a i * c i) := by
  intro n a b c s ha hb hc hab hs0 hs1
  apply Finset.sum_le_sum
  intro i _
  have hai := ha i
  have hbi := hb i
  have hci := hc i
  have hsum := hab i
  have ha1 : a i ≤ 1 := by linarith
  have hb1 : b i ≤ 1 := by linarith
  have hc2 : 0 ≤ c i ^ 2 := sq_nonneg (c i)
  have hrew1 : c i * a i * c i = c i ^ 2 * a i := by ring
  have hrew2 : c i * b i * c i = c i ^ 2 * b i := by ring
  rw [hrew1, hrew2]
  rw [Real.rpow_add' (mul_nonneg hc2 hai) (by linarith), Real.rpow_one]
  rw [Real.mul_rpow hc2 hai, Real.mul_rpow hc2 hbi]
  have has : a i ^ s ≤ 1 := Real.rpow_le_one hai ha1 hs0.le
  have hbs : b i ≤ b i ^ s := by
    by_cases hbz : b i = 0
    · rw [hbz, Real.zero_rpow hs0.ne']
    · have hbp : 0 < b i := lt_of_le_of_ne hbi (Ne.symm hbz)
      have := Real.rpow_le_rpow_of_exponent_ge hbp hb1 hs1.le
      rwa [Real.rpow_one] at this
  have hfact : 0 ≤ c i ^ 2 * a i * (c i ^ 2) ^ s := by positivity
  calc c i ^ 2 * a i * ((c i ^ 2) ^ s * a i ^ s) * b i
      = c i ^ 2 * a i * (c i ^ 2) ^ s * (a i ^ s * b i) := by ring
    _ ≤ c i ^ 2 * a i * (c i ^ 2) ^ s * (1 * b i ^ s) := by
        apply mul_le_mul_of_nonneg_left _ hfact
        exact mul_le_mul has hbs hbi zero_le_one
    _ = (c i ^ 2) ^ s * b i ^ s * (c i ^ 2 * a i) := by ring

end OMA.P_mo_431996

theorem OMA.solution : type_of% @OMA.S_mo_431996.main :=
  OMA.P_mo_431996.proof
