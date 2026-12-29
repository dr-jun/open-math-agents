import OMAStatements.S_mo_283344_c2

namespace OMA.P_mo_283344_c2

open Matrix OMA.S_mo_283344_c2

private def x : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, -2]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![1, 0]
  | 3 => WithLp.toLp 2 ![2, 1]

private def x' : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, -2]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![-2, 2]
  | 3 => WithLp.toLp 2 ![-1, 3]

private def y : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1

private noncomputable def β : Fin 2 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 6

private noncomputable def β' : Fin 2 → ℝ
  | 0 => -1 / 3
  | 1 => 1 / 9

private lemma gram_x_det : ((design x)ᵀ * design x).det = 36 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, design, Matrix.of_apply, Fin.sum_univ_four]
  norm_num [x]

private lemma gram_x'_det : ((design x')ᵀ * design x').det = 27 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, design, Matrix.of_apply, Fin.sum_univ_four]
  norm_num [x']

private lemma isUnit_gram_x : IsUnit ((design x)ᵀ * design x) := by
  rw [Matrix.isUnit_iff_isUnit_det, gram_x_det]
  norm_num

private lemma isUnit_gram_x' : IsUnit ((design x')ᵀ * design x') := by
  rw [Matrix.isUnit_iff_isUnit_det, gram_x'_det]
  norm_num

private lemma adm_x : Admissible 0 1 x y := by
  refine ⟨by norm_num, ?_, ?_, ?_, isUnit_gram_x⟩
  · intro i; fin_cases i <;> simp [y]
  · refine ⟨0, 1, by simp [y], by simp [y], ?_⟩
    intro h
    have h0 := congrArg (fun v => v 0) h
    norm_num [x] at h0
  · refine ⟨2, 3, by simp [y], by simp [y], ?_⟩
    intro h
    have h0 := congrArg (fun v => v 0) h
    norm_num [x] at h0

private lemma adm_x' : Admissible 0 1 x' y := by
  refine ⟨by norm_num, ?_, ?_, ?_, isUnit_gram_x'⟩
  · intro i; fin_cases i <;> simp [y]
  · refine ⟨0, 1, by simp [y], by simp [y], ?_⟩
    intro h
    have h0 := congrArg (fun v => v 0) h
    norm_num [x'] at h0
  · refine ⟨2, 3, by simp [y], by simp [y], ?_⟩
    intro h
    have h0 := congrArg (fun v => v 0) h
    norm_num [x'] at h0

private lemma coeff_eq_of_normal {N d : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin d))
    (w : Fin N → ℝ) (b : Fin d → ℝ)
    (hdet : IsUnit ((design z)ᵀ * design z).det)
    (hnorm : ((design z)ᵀ * design z) *ᵥ b = (design z)ᵀ *ᵥ w) :
    coeff z w = b := by
  unfold coeff
  rw [← hnorm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private lemma coeff_x : coeff x y = β := by
  apply coeff_eq_of_normal x y β (by rw [gram_x_det]; norm_num)
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      design, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;>
    norm_num [x, y, β]

private lemma coeff_x' : coeff x' y = β' := by
  apply coeff_eq_of_normal x' y β' (by rw [gram_x'_det]; norm_num)
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      design, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;>
    norm_num [x', y, β']

private lemma norm_sq_vec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_cond :
    ∀ i j k, y i = y j → y j ≠ y k →
      ‖x i - x j‖ = ‖x' i - x' j‖ ∧ ‖x i - x k‖ < ‖x' i - x' k‖ := by
  intro i j k hij hjk
  constructor
  · have hsub : x i - x j = x' i - x' j := by
      ext t
      fin_cases i <;> fin_cases j <;> fin_cases t <;>
        simp [y] at hij <;> norm_num [x, x']
    rw [hsub]
  · have hsq : ‖x i - x k‖ ^ 2 < ‖x' i - x' k‖ ^ 2 := by
      rw [norm_sq_vec, norm_sq_vec, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [y] at hij hjk <;> norm_num [x, x']
    nlinarith [norm_nonneg (x i - x k), norm_nonneg (x' i - x' k)]

private lemma residual_lt :
    ‖S_mo_283344_c2.residual x y‖ < ‖S_mo_283344_c2.residual x' y‖ := by
  have hsq : ‖S_mo_283344_c2.residual x y‖ ^ 2 < ‖S_mo_283344_c2.residual x' y‖ ^ 2 := by
    unfold S_mo_283344_c2.residual
    rw [coeff_x, coeff_x', norm_sq_vec, norm_sq_vec, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct,
      design, Matrix.of_apply, Fin.sum_univ_two]
    norm_num [x, x', y, β, β']
  nlinarith [norm_nonneg (S_mo_283344_c2.residual x y), norm_nonneg (S_mo_283344_c2.residual x' y)]

private lemma not_weak : ¬ WeakConjecture := by
  intro hw
  have hle : ‖S_mo_283344_c2.residual x y‖ ≥ ‖S_mo_283344_c2.residual x' y‖ :=
    hw 4 2 0 1 x x' y adm_x adm_x' fun i j k hij hjk =>
      ⟨(dist_cond i j k hij hjk).1, (dist_cond i j k hij hjk).2.le⟩
  exact not_lt_of_ge hle residual_lt

private lemma not_strict : ¬ StrictConjecture := by
  intro hs
  have hgt : ‖S_mo_283344_c2.residual x y‖ > ‖S_mo_283344_c2.residual x' y‖ :=
    hs 4 2 0 1 x x' y adm_x adm_x' dist_cond
  exact not_lt_of_ge hgt.le residual_lt

end OMA.P_mo_283344_c2

theorem OMA.solution : type_of% @OMA.S_mo_283344_c2.main :=
  ⟨OMA.P_mo_283344_c2.not_strict, OMA.P_mo_283344_c2.not_weak⟩
