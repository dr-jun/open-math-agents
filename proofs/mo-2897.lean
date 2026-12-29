import OMAStatements.S_mo_2897

namespace OMA.P_mo_2897

private lemma proof :
    ∃ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 ∧
      Complex.normSq (star a * b + star b * a) = 1 / 3 ∧
      Complex.normSq (star a * a - star b * b) = 1 / 3 ∧
      Complex.normSq (star a * b - star b * a) = 1 / 3 := by
  let s : ℝ := Real.sqrt 3
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1_nn : 0 ≤ (1 + 1 / s) / 2 := by positivity
  have h2_nn : 0 ≤ (1 - 1 / s) / 2 := by
    have : 1 / s ≤ 1 := (div_le_one hs_pos).mpr (by nlinarith [hs2, hs_pos])
    linarith
  let x : ℝ := Real.sqrt ((1 + 1 / s) / 2)
  let y : ℝ := Real.sqrt ((1 - 1 / s) / 2)
  let r2 : ℝ := Real.sqrt 2
  have hx2 : x ^ 2 = (1 + 1 / s) / 2 := Real.sq_sqrt h1_nn
  have hy2 : y ^ 2 = (1 - 1 / s) / 2 := Real.sq_sqrt h2_nn
  have hr2 : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrne : r2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsne : s ≠ 0 := hs_pos.ne'
  have hxy2 : x ^ 2 * y ^ 2 = 1 / 6 := by
    rw [hx2, hy2]
    field_simp [hsne]
    nlinarith [hs2]
  have hbr : (y / r2) ^ 2 + (y / r2) ^ 2 = y ^ 2 := by
    field_simp [hrne]
    nlinarith [hr2]
  have hpair : (x * (y / r2) + x * (y / r2)) ^ 2 = 1 / 3 := by
    have : (x * (y / r2) + x * (y / r2)) ^ 2 = 4 * (x ^ 2 * y ^ 2) / r2 ^ 2 := by ring
    rw [this, hxy2, hr2]; norm_num
  refine ⟨⟨x, 0⟩, ⟨y / r2, y / r2⟩, ?_, ?_, ?_, ?_⟩
  · simp [Complex.normSq_apply, ← sq]
    linarith [hx2, hy2, hbr]
  · simp [Complex.normSq_apply, ← sq]
    linarith [hpair]
  · simp [Complex.normSq_apply, ← sq]
    have hsub : x ^ 2 - ((y / r2) ^ 2 + (y / r2) ^ 2) = 1 / s := by
      linarith [hx2, hy2, hbr]
    have hinv : (1 / s) ^ 2 = 1 / 3 := by field_simp [hsne]; linarith [hs2]
    rw [hsub, hinv]; norm_num
  · simp [Complex.normSq_apply, ← sq]
    linarith [hpair]

end OMA.P_mo_2897

theorem OMA.solution : type_of% @OMA.S_mo_2897.main :=
  OMA.P_mo_2897.proof
