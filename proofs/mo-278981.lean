import OMAStatements.S_mo_278981

namespace OMA.P_mo_278981

open OMA.S_mo_278981 Matrix

private def Hcomplex {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ :=
  (Hreal A).map (Complex.ofRealHom : ℝ →+* ℂ)

private def Pblock (m : ℕ) : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ :=
  fun p q => if p.1 = q.1 then ![![1, 1], ![Complex.I, -Complex.I]] p.2 q.2 else 0

private noncomputable def Pinv (m : ℕ) : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ :=
  fun p q => if p.1 = q.1 then ![![(1 / 2 : ℂ), -Complex.I / 2], ![(1 / 2 : ℂ), Complex.I / 2]] p.2 q.2 else 0

private def Dblock {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ :=
  fun p q => if p.2 = q.2 then (if p.2 = 0 then star (A p.1 q.1) else A p.1 q.1) else 0

private lemma Pinv_mul_P (m : ℕ) : Pinv m * Pblock m = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Pinv, Pblock, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two] <;>
        try (simp only [neg_div, neg_mul, neg_neg, div_mul_eq_mul_div, Complex.I_mul_I]; norm_num)
    · simp [hij]
  · intro k _ hki; simp [hki.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma Hcomplex_mul_P {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    Hcomplex A * Pblock m = Pblock m * Dblock A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Hcomplex, Hreal, Pblock, Dblock,
    Matrix.map_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · fin_cases a <;> fin_cases b <;>
        simp [Fin.sum_univ_two, Complex.ext_iff]
    · intro k _ hki; simp [hki.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro k _ hkj; simp [hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma det_Dblock {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    (Dblock A).det = star A.det * A.det := by
  let e : (Fin m ⊕ Fin m) ≃ (Fin m × Fin 2) :=
    { toFun := Sum.elim (fun i => (i, 0)) (fun i => (i, 1))
      invFun := fun p => if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
      left_inv := fun s => by cases s <;> simp
      right_inv := fun ⟨i, a⟩ => by fin_cases a <;> simp }
  have hre : Matrix.reindex e.symm e.symm (Dblock A) =
      Matrix.fromBlocks (A.map (starRingEnd ℂ)) 0 0 A := by
    ext x y
    cases x <;> cases y <;> simp [e, Dblock, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Matrix.det_reindex_self e.symm (Dblock A), hre, Matrix.det_fromBlocks_zero₁₂]
  have hd : (A.map (starRingEnd ℂ)).det = star A.det :=
    (RingHom.map_det (starRingEnd ℂ) A).symm
  rw [hd]

private lemma proof : ∀ (m : ℕ) (H : Matrix (Fin m) (Fin m) ℂ), H.IsHermitian →
    H.det.im = 0 ∧ (Hreal H).det = (H.det.re) ^ 2 := by
  intro m H hH
  have hconj : star H.det = H.det := by
    rw [← Matrix.det_conjTranspose, hH.eq]
  have him : H.det.im = 0 := by
    have := congrArg Complex.im hconj
    simp at this
    linarith
  refine ⟨him, ?_⟩
  have hdet_eq : ((Hreal H).det : ℂ) = star H.det * H.det := by
    have hmap : ((Hreal H).det : ℂ) = (Hcomplex H).det := by
      exact (RingHom.map_det (Complex.ofRealHom : ℝ →+* ℂ) (Hreal H))
    rw [hmap, ← det_Dblock H]
    have hmul : Pinv m * Hcomplex H * Pblock m = Dblock H := by
      rw [mul_assoc, Hcomplex_mul_P, ← mul_assoc, Pinv_mul_P, one_mul]
    rw [← hmul, Matrix.det_mul, Matrix.det_mul]
    have hinv_det : (Pinv m).det * (Pblock m).det = 1 := by
      rw [← Matrix.det_mul, Pinv_mul_P, Matrix.det_one]
    have hstep : (Pinv m).det * (Hcomplex H).det * (Pblock m).det =
        (Pinv m).det * (Pblock m).det * (Hcomplex H).det := by ring
    rw [hstep, hinv_det, one_mul]
  have hre_sq : star H.det * H.det = (((H.det.re) ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [him, sq]
    · simp [him, ← Complex.ofReal_pow]
  exact Complex.ofReal_injective (hdet_eq.trans hre_sq)

end OMA.P_mo_278981

theorem OMA.solution : type_of% @OMA.S_mo_278981.main :=
  OMA.P_mo_278981.proof
