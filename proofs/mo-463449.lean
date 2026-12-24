import OMAStatements.S_mo_463449

namespace OMA.MO463449

open Matrix

private abbrev MatC (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
private abbrev MatR (N : ℕ) := Matrix (Fin N) (Fin N) ℝ

private def conjMat {N : ℕ} (A : MatC N) : MatC N := A.map star
private def reMat {N : ℕ} (A : MatC N) : MatR N := A.map Complex.re
private def imMat {N : ℕ} (A : MatC N) : MatR N := A.map Complex.im

private lemma conjMat_one (N : ℕ) : conjMat (1 : MatC N) = 1 := by
  ext i j
  simp [conjMat, Matrix.one_apply]

private lemma conjMat_mul {N : ℕ} (A B : MatC N) :
    conjMat (A * B) = conjMat A * conjMat B := by
  ext i j
  simp [conjMat, Matrix.mul_apply]

private lemma conjMat_eq_conjTranspose_transpose {N : ℕ} (A : MatC N) :
    conjMat A = Aᴴᵀ := by
  ext i j
  simp [conjMat, Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma transpose_mul_conjMat_of_unitary {N : ℕ} (A : Matrix.unitaryGroup (Fin N) ℂ) :
    A.1ᵀ * conjMat A.1 = 1 := by
  have h : A.1ᴴ * A.1 = 1 := (Matrix.mem_unitaryGroup_iff'.1 A.2)
  have ht := congrArg (fun M => Mᵀ) (congrArg conjMat h)
  ext i j
  have hij := congrArg (fun M => M j i) ht
  simpa [conjMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.one_apply, mul_comm] using hij

private lemma mul_conjMat_transpose_of_unitary {N : ℕ} (A : Matrix.unitaryGroup (Fin N) ℂ) :
    conjMat A.1 * A.1ᵀ = 1 := by
  have h : A.1 * A.1ᴴ = 1 := (Matrix.mem_unitaryGroup_iff.1 A.2)
  have h' : conjMat (A.1 * A.1ᴴ) = conjMat (1 : MatC N) := congrArg conjMat h
  rw [conjMat_mul, conjMat_one] at h'
  have : conjMat A.1ᴴ = A.1ᵀ := by
    ext i j; simp [conjMat, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rwa [this] at h'

private def embSp {N : ℕ} (A : MatC N) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks A 0 0 (conjMat A)

private def f1Hom (N : ℕ) :
    Matrix.unitaryGroup (Fin N) ℂ →* Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ where
  toFun A := ⟨embSp A.1, by
    rw [Matrix.mem_unitaryGroup_iff]
    change embSp A.1 * (embSp A.1)ᴴ = 1
    simp only [embSp, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    have h1 : A.1 * A.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 A.2
    have h2 : conjMat A.1 * (conjMat A.1)ᴴ = 1 := by
      have ht : (conjMat A.1)ᴴ = A.1ᵀ := by
        ext i j; simp [conjMat, Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [ht]
      exact mul_conjMat_transpose_of_unitary A
    rw [h1, h2, Matrix.fromBlocks_one]⟩
  map_one' := by
    apply Subtype.ext
    simp [embSp, conjMat_one, Matrix.fromBlocks_one]
  map_mul' A B := by
    apply Subtype.ext
    simp [embSp, conjMat_mul, Matrix.fromBlocks_multiply]

private lemma f1Hom_mem_symplectic (N : ℕ) (A : Matrix.unitaryGroup (Fin N) ℂ) :
    (f1Hom N A : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) ∈ Matrix.symplecticGroup (Fin N) ℂ := by
  rw [SymplecticGroup.mem_iff]
  change embSp A.1 * Matrix.J (Fin N) ℂ * (embSp A.1)ᵀ = Matrix.J (Fin N) ℂ
  have h1 : A.1 * (conjMat A.1)ᵀ = 1 := by
    have ht : (conjMat A.1)ᵀ = A.1ᴴ := by
      ext i j; simp [conjMat, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [ht]
    exact Matrix.mem_unitaryGroup_iff.1 A.2
  have h2 : conjMat A.1 * A.1ᵀ = 1 := mul_conjMat_transpose_of_unitary A
  simp [embSp, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h1, h2]

private lemma f1Hom_injective (N : ℕ) : Function.Injective (f1Hom N) := by
  intro A B h
  apply Subtype.ext
  ext i j
  have hij := congrArg (fun M => M.1 (Sum.inl i) (Sum.inl j)) h
  simpa [f1Hom, embSp] using hij

private def embO {N : ℕ} (A : MatC N) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (reMat A) (-(imMat A)) (imMat A) (reMat A)

private lemma reMat_one (N : ℕ) : reMat (1 : MatC N) = 1 := by
  ext i j; simp [reMat, Matrix.one_apply]; split_ifs <;> simp

private lemma imMat_one (N : ℕ) : imMat (1 : MatC N) = 0 := by
  ext i j; simp [imMat, Matrix.one_apply]; split_ifs <;> simp

private lemma reMat_mul {N : ℕ} (A B : MatC N) :
    reMat (A * B) = reMat A * reMat B - imMat A * imMat B := by
  ext i j
  simp [reMat, imMat, Matrix.mul_apply, Complex.mul_re, Finset.sum_sub_distrib]

private lemma imMat_mul {N : ℕ} (A B : MatC N) :
    imMat (A * B) = reMat A * imMat B + imMat A * reMat B := by
  ext i j
  simp [reMat, imMat, Matrix.mul_apply, Complex.mul_im, Finset.sum_add_distrib]

private lemma embO_mul {N : ℕ} (A B : MatC N) :
    embO (A * B) = embO A * embO B := by
  simp only [embO, Matrix.fromBlocks_multiply, reMat_mul, imMat_mul]
  ext (i | i) (j | j) <;> simp [sub_eq_add_neg, add_comm]

private lemma embO_conjTranspose {N : ℕ} (A : MatC N) :
    (embO A)ᵀ = embO Aᴴ := by
  ext (i | i) (j | j) <;>
    simp [embO, reMat, imMat, Matrix.transpose_apply, Matrix.conjTranspose_apply]

private def f2Hom (N : ℕ) :
    Matrix.unitaryGroup (Fin N) ℂ →* Matrix.orthogonalGroup (Fin N ⊕ Fin N) ℝ where
  toFun A := ⟨embO A.1, by
    rw [Matrix.mem_orthogonalGroup_iff']
    change (embO A.1)ᵀ * embO A.1 = 1
    rw [embO_conjTranspose, ← embO_mul]
    have hA : A.1ᴴ * A.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 A.2
    rw [hA]
    simp [embO, reMat_one, imMat_one, Matrix.fromBlocks_one]⟩
  map_one' := by
    apply Subtype.ext
    simp [embO, reMat_one, imMat_one, Matrix.fromBlocks_one]
  map_mul' A B := by
    apply Subtype.ext
    exact embO_mul A.1 B.1

private lemma f2Hom_injective (N : ℕ) : Function.Injective (f2Hom N) := by
  intro A B h
  apply Subtype.ext
  ext i j
  apply Complex.ext
  · have := congrArg (fun M => M.1 (Sum.inl i) (Sum.inl j)) h
    simpa [f2Hom, embO, reMat] using this
  · have := congrArg (fun M => M.1 (Sum.inr i) (Sum.inl j)) h
    simpa [f2Hom, embO, imMat] using this

end OMA.MO463449

theorem OMA.solution : type_of% @OMA.S_mo_463449.main := by
  intro N
  exact ⟨⟨OMA.MO463449.f1Hom N, OMA.MO463449.f1Hom_injective N,
           OMA.MO463449.f1Hom_mem_symplectic N⟩,
         ⟨OMA.MO463449.f2Hom N, OMA.MO463449.f2Hom_injective N⟩⟩
