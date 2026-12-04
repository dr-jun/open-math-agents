import OMAStatements.S_mo_164933

open scoped Matrix Kronecker

-- Credit: @dr-jun
theorem OMA.solution : type_of% @OMA.S_mo_164933.main := by
  intro n p X S y hX hS
  have hSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hSinvL : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have hXinv : (Xᵀ * X) * (Xᵀ * X)⁻¹ = 1 := Matrix.mul_nonsing_inv (Xᵀ * X) hX
  have hW : (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ =
      S⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [OMA.S_mo_164933.stackedCov, ← Matrix.mul_kronecker_mul, hSinv, mul_one,
      Matrix.one_kronecker_one]
  have hXt : (OMA.S_mo_164933.stackedDesign X)ᵀ =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Xᵀ := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [OMA.S_mo_164933.stackedDesign, Matrix.one_apply, eq_comm]
  have hGram : (OMA.S_mo_164933.stackedDesign X)ᵀ *
      (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ * OMA.S_mo_164933.stackedDesign X =
      S⁻¹ ⊗ₖ (Xᵀ * X) := by
    rw [hXt, hW, OMA.S_mo_164933.stackedDesign, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, one_mul, mul_one, Matrix.mul_one]
  have hCov : OMA.S_mo_164933.glsCov X S = S ⊗ₖ (Xᵀ * X)⁻¹ := by
    unfold OMA.S_mo_164933.glsCov
    dsimp only
    rw [hGram]
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_kronecker_mul, hSinvL, hXinv, Matrix.one_kronecker_one]
  constructor
  · intro k j
    unfold OMA.S_mo_164933.glsEstimate OMA.S_mo_164933.olsEstimate
    have hMat : ((OMA.S_mo_164933.stackedDesign X)ᵀ *
        (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ * OMA.S_mo_164933.stackedDesign X)⁻¹ *
        (OMA.S_mo_164933.stackedDesign X)ᵀ * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ((Xᵀ * X)⁻¹ * Xᵀ) := by
      have hGinv : ((OMA.S_mo_164933.stackedDesign X)ᵀ *
          (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ * OMA.S_mo_164933.stackedDesign X)⁻¹ =
          S ⊗ₖ (Xᵀ * X)⁻¹ := hCov
      rw [hGinv, hXt, hW, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        mul_one, hSinv, Matrix.mul_one]
    change (((OMA.S_mo_164933.stackedDesign X)ᵀ *
        (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ * OMA.S_mo_164933.stackedDesign X)⁻¹ *
        (OMA.S_mo_164933.stackedDesign X)ᵀ * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹).mulVec y (k, j) = _
    rw [hMat]
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · intro k j₁ j₂
    rw [hCov]
    rfl
