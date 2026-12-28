import OMAStatements.S_mo_303008_c2

namespace OMA.P_mo_303008_c2

open Matrix OMA.S_mo_303008_c2

private def U (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) : GL (Fin n ⊕ Fin n) ℝ where
  val := fromBlocks 1 C 0 1
  inv := fromBlocks 1 (-C) 0 1
  val_inv := by rw [fromBlocks_multiply]; simp [fromBlocks_one]
  inv_val := by rw [fromBlocks_multiply]; simp [fromBlocks_one]

private def L (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) : GL (Fin n ⊕ Fin n) ℝ where
  val := fromBlocks 1 0 C 1
  inv := fromBlocks 1 0 (-C) 1
  val_inv := by rw [fromBlocks_multiply]; simp [fromBlocks_one]
  inv_val := by rw [fromBlocks_multiply]; simp [fromBlocks_one]

private lemma U_mem {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm) :
    U n C ∈ Subgroup.closure (shears n) :=
  Subgroup.subset_closure ⟨C, hC, Or.inl rfl⟩

private lemma L_mem {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm) :
    L n C ∈ Subgroup.closure (shears n) :=
  Subgroup.subset_closure ⟨C, hC, Or.inr rfl⟩

private lemma shears_subset_sp (n : ℕ) :
    ∀ g ∈ shears n, (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ∈ symplecticGroup (Fin n) ℝ := by
  rintro g ⟨C, hC, h | h⟩ <;> rw [h, SymplecticGroup.fromBlocks_mem_iff]
  · simp [hC.eq]
  · simp [hC.eq]

private lemma diag_symm_mem {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (hu : IsUnit S.det) :
    ∃ g ∈ Subgroup.closure (shears n),
      (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = fromBlocks S 0 0 S⁻¹ := by
  have hSinv_symm : S⁻¹.IsSymm := hS.inv
  have hmul1 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hu
  have hmul2 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hu
  let W : GL (Fin n ⊕ Fin n) ℝ := U n (-1) * L n 1 * U n (-1)
  have hW_mem : W ∈ Subgroup.closure (shears n) :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (U_mem (by rw [Matrix.IsSymm, transpose_neg, Matrix.isSymm_one.eq])) (L_mem Matrix.isSymm_one))
      (U_mem (by rw [Matrix.IsSymm, transpose_neg, Matrix.isSymm_one.eq]))
  have hSinv_neg : (-S⁻¹).IsSymm := by rw [Matrix.IsSymm, transpose_neg, hSinv_symm.eq]
  let g : GL (Fin n ⊕ Fin n) ℝ := U n S * L n (-S⁻¹) * U n S * W
  refine ⟨g, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (U_mem hS)
    (L_mem hSinv_neg)) (U_mem hS)) hW_mem, ?_⟩
  have hstep1 :
      fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) S (0 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) *
      fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin n) ℝ) (-S⁻¹) (1 : Matrix (Fin n) (Fin n) ℝ) *
      fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) S (0 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) =
      fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) S (-S⁻¹) (0 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [one_mul, mul_one, mul_zero, add_zero, zero_add, neg_mul, mul_neg,
      hmul1, hmul2, add_neg_cancel, neg_add_cancel, zero_mul]
  have hstep2 :
      fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (-1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) *
      fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) *
      fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (-1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) =
      fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) (-1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp [add_neg_cancel, neg_add_cancel]
  change (fromBlocks 1 S 0 1 * fromBlocks 1 0 (-S⁻¹) 1 * fromBlocks 1 S 0 1) *
    (fromBlocks 1 (-1) 0 1 * fromBlocks 1 0 1 1 * fromBlocks 1 (-1) 0 1) = fromBlocks S 0 0 S⁻¹
  rw [hstep1, hstep2, fromBlocks_multiply]
  simp [neg_neg]

private def diagGL {n : ℕ} (P : GL (Fin n) ℝ) : GL (Fin n ⊕ Fin n) ℝ where
  val := fromBlocks (P : Matrix (Fin n) (Fin n) ℝ) 0 0 ((↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
  inv := fromBlocks (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) 0 0 ((P : Matrix (Fin n) (Fin n) ℝ)ᵀ)
  val_inv := by
    rw [fromBlocks_multiply]
    have h1 : (P : Matrix (Fin n) (Fin n) ℝ) * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) = 1 := Units.mul_inv P
    have h2 : (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ * (P : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
      rw [← transpose_mul, h1, transpose_one]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    rw [h1, h2, fromBlocks_one]
  inv_val := by
    rw [fromBlocks_multiply]
    have h1 : (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) * (P : Matrix (Fin n) (Fin n) ℝ) = 1 := Units.inv_mul P
    have h2 : (P : Matrix (Fin n) (Fin n) ℝ)ᵀ * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
      rw [← transpose_mul, h1, transpose_one]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    rw [h1, h2, fromBlocks_one]

private lemma diagGL_mul {n : ℕ} (P Q : GL (Fin n) ℝ) :
    diagGL (P * Q) = diagGL P * diagGL Q := by
  ext1
  change fromBlocks ((P : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)) 0 0
      (((Q⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * ((P⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))ᵀ =
    fromBlocks (P : Matrix (Fin n) (Fin n) ℝ) 0 0 (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ *
    fromBlocks (Q : Matrix (Fin n) (Fin n) ℝ) 0 0 (↑(Q⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ
  rw [fromBlocks_multiply]
  simp [transpose_mul]

private lemma diagGL_mem_of_symm {n : ℕ} (P : GL (Fin n) ℝ)
    (hP : (P : Matrix (Fin n) (Fin n) ℝ).IsSymm) :
    diagGL P ∈ Subgroup.closure (shears n) := by
  have hu : IsUnit (P : Matrix (Fin n) (Fin n) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  obtain ⟨g, hg, hval⟩ := diag_symm_mem hP hu
  have heq : diagGL P = g := by
    ext1
    rw [hval]
    change fromBlocks (P : Matrix (Fin n) (Fin n) ℝ) 0 0 (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ =
      fromBlocks (P : Matrix (Fin n) (Fin n) ℝ) 0 0 (P : Matrix (Fin n) (Fin n) ℝ)⁻¹
    congr 1
    have hinv : (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) = (P : Matrix (Fin n) (Fin n) ℝ)⁻¹ := by
      have h1 := Matrix.mul_nonsing_inv (P : Matrix (Fin n) (Fin n) ℝ) hu
      calc (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)
          = (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) * ((P : Matrix (Fin n) (Fin n) ℝ) * (P : Matrix (Fin n) (Fin n) ℝ)⁻¹) := by rw [h1, mul_one]
        _ = ((↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) * (P : Matrix (Fin n) (Fin n) ℝ)) * (P : Matrix (Fin n) (Fin n) ℝ)⁻¹ := (mul_assoc _ _ _).symm
        _ = (P : Matrix (Fin n) (Fin n) ℝ)⁻¹ := by rw [Units.inv_mul, one_mul]
    rw [hinv, hP.inv.eq]
  rw [heq]; exact hg

private lemma diagGL_transvection_mem {n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    ∀ u : GL (Fin n) ℝ, (u : Matrix (Fin n) (Fin n) ℝ) = Matrix.transvection i j t →
      diagGL u ∈ Subgroup.closure (shears n) := by
  intro u hu_val
  let σ := Equiv.swap i j
  let S1 : Matrix (Fin n) (Fin n) ℝ := fun r c => if r = σ c then 1 else 0
  let S2 : Matrix (Fin n) (Fin n) ℝ := S1 + Matrix.single j j t
  let S2inv : Matrix (Fin n) (Fin n) ℝ := S1 - Matrix.single i i t
  have hS1_mul : ∀ M : Matrix (Fin n) (Fin n) ℝ, S1 * M = fun r c => M (σ r) c := by
    intro M; ext r c; rw [Matrix.mul_apply, Finset.sum_eq_single (σ r)]
    · simp [S1, σ, Equiv.swap_apply_self]
    · intro k _ hk
      have hne : r ≠ σ k := fun h => hk (by rw [h, Equiv.swap_apply_self])
      simp [S1, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmul_S1 : ∀ M : Matrix (Fin n) (Fin n) ℝ, M * S1 = fun r c => M r (σ c) := by
    intro M; ext r c; rw [Matrix.mul_apply, Finset.sum_eq_single (σ c)]
    · simp [S1]
    · intro k _ hk; simp [S1, hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hS1_sq : S1 * S1 = 1 := by
    rw [hS1_mul]; ext r c; rw [Matrix.one_apply]
    change (if σ r = σ c then (1 : ℝ) else 0) = if r = c then 1 else 0
    simp [σ.injective.eq_iff]
  have hS1_symm : S1.IsSymm := by
    ext r c; change (if c = σ r then (1 : ℝ) else 0) = if r = σ c then 1 else 0
    have : (c = σ r) ↔ (r = σ c) := by
      constructor <;> intro h <;> rw [h, Equiv.swap_apply_self]
    simp [this]
  have hS2_symm : S2.IsSymm := by
    ext r c
    change S1 c r + Matrix.single j j t c r = S1 r c + Matrix.single j j t r c
    rw [show S1 c r = S1 r c from congr_fun (congr_fun hS1_symm r) c]
    simp [Matrix.single_apply, and_comm]
  have hS1_single_i : S1 * Matrix.single i i t = Matrix.single j i t := by
    rw [hS1_mul]; ext r c
    change Matrix.single i i t (σ r) c = Matrix.single j i t r c
    have hiff : (i = σ r) ↔ (j = r) := by
      constructor
      · intro h; have := congr_arg σ h; simpa [σ] using this
      · intro h; simp [← h, σ]
    simp only [Matrix.single_apply, hiff]
  have hS1_single_j : S1 * Matrix.single j j t = Matrix.single i j t := by
    rw [hS1_mul]; ext r c
    change Matrix.single j j t (σ r) c = Matrix.single i j t r c
    have hiff : (j = σ r) ↔ (i = r) := by
      constructor
      · intro h; have := congr_arg σ h; simpa [σ] using this
      · intro h; simp [← h, σ]
    simp only [Matrix.single_apply, hiff]
  have hsingle_j_S1 : Matrix.single j j t * S1 = Matrix.single j i t := by
    rw [hmul_S1]; ext r c
    change Matrix.single j j t r (σ c) = Matrix.single j i t r c
    have hiff : (j = σ c) ↔ (i = c) := by
      constructor
      · intro h; have := congr_arg σ h; simpa [σ] using this
      · intro h; simp [← h, σ]
    simp only [Matrix.single_apply, hiff]
  have hsingle_i_S1 : Matrix.single i i t * S1 = Matrix.single i j t := by
    rw [hmul_S1]; ext r c
    change Matrix.single i i t r (σ c) = Matrix.single i j t r c
    have hiff : (i = σ c) ↔ (j = c) := by
      constructor
      · intro h; have := congr_arg σ h; simpa [σ] using this
      · intro h; simp [← h, σ]
    simp only [Matrix.single_apply, hiff]
  have hji_zero : Matrix.single j j t * Matrix.single i i t = (0 : Matrix (Fin n) (Fin n) ℝ) := by
    ext r c; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Matrix.single_apply]
    by_cases hkj : j = k
    · subst hkj; simp [hij]
    · simp [hkj]
  have hij_zero : Matrix.single i i t * Matrix.single j j t = (0 : Matrix (Fin n) (Fin n) ℝ) := by
    ext r c; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Matrix.single_apply]
    by_cases hki : i = k
    · subst hki; simp [Ne.symm hij]
    · simp [hki]
  have hS2_r : S2 * S2inv = 1 := by
    change (S1 + Matrix.single j j t) * (S1 - Matrix.single i i t) = 1
    rw [mul_sub, add_mul, add_mul, hS1_sq, hS1_single_i, hsingle_j_S1, hji_zero]
    abel
  have hS2_l : S2inv * S2 = 1 := by
    change (S1 - Matrix.single i i t) * (S1 + Matrix.single j j t) = 1
    rw [mul_add, sub_mul, sub_mul, hS1_sq, hS1_single_j, hsingle_i_S1, hij_zero]
    abel
  have hprod : S1 * S2 = Matrix.transvection i j t := by
    change S1 * (S1 + Matrix.single j j t) = 1 + Matrix.single i j t
    rw [mul_add, hS1_sq, hS1_single_j]
  let g1 : GL (Fin n) ℝ := ⟨S1, S1, hS1_sq, hS1_sq⟩
  let g2 : GL (Fin n) ℝ := ⟨S2, S2inv, hS2_r, hS2_l⟩
  have heq : u = g1 * g2 := by ext1; exact hu_val.trans hprod.symm
  rw [heq, diagGL_mul]
  exact Subgroup.mul_mem _ (diagGL_mem_of_symm g1 hS1_symm) (diagGL_mem_of_symm g2 hS2_symm)

private lemma diagGL_mem_all {n : ℕ} (P : GL (Fin n) ℝ) :
    diagGL P ∈ Subgroup.closure (shears n) := by
  let prop : Matrix (Fin n) (Fin n) ℝ → Prop := fun M =>
    ∀ u : GL (Fin n) ℝ, (u : Matrix (Fin n) (Fin n) ℝ) = M → diagGL u ∈ Subgroup.closure (shears n)
  have hdetP : (P : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero
  exact Matrix.diagonal_transvection_induction_of_det_ne_zero prop (P : Matrix (Fin n) (Fin n) ℝ) hdetP
    (fun d _ u hu => diagGL_mem_of_symm u (by rw [hu]; exact Matrix.isSymm_diagonal d))
    (fun t u hu => diagGL_transvection_mem t.hij t.c u hu)
    (fun A B hA hB pA pB u hu => by
      let uA : GL (Fin n) ℝ := (Matrix.isUnit_iff_isUnit_det A |>.mpr (isUnit_iff_ne_zero.mpr hA)).unit
      let uB : GL (Fin n) ℝ := (Matrix.isUnit_iff_isUnit_det B |>.mpr (isUnit_iff_ne_zero.mpr hB)).unit
      have hAB : u = uA * uB := by
        ext1
        exact hu.trans (by
          change A * B = (uA : Matrix (Fin n) (Fin n) ℝ) * (uB : Matrix (Fin n) (Fin n) ℝ)
          rfl)
      rw [hAB, diagGL_mul]
      exact Subgroup.mul_mem _ (pA uA rfl) (pB uB rfl))
    P rfl

private lemma exists_symm_unit_add_mul {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℝ)
    (hAC : Aᵀ * C = Cᵀ * A) (hrank : ∀ v : Fin n → ℝ, A.mulVec v = 0 → C.mulVec v = 0 → v = 0) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, S.IsSymm ∧ IsUnit (A + S * C).det := by
  let E := EuclideanSpace ℝ (Fin n)
  let ATlin : E →ₗ[ℝ] E := Matrix.toEuclideanLin Aᵀ
  let K : Submodule ℝ E := LinearMap.ker ATlin
  let pK : E →ₗ[ℝ] E := K.starProjection.toLinearMap
  let S : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis pK
  have hrep : ∀ a b : Fin n, S a b = (pK (EuclideanSpace.basisFun (Fin n) ℝ b)).ofLp a := fun a b => by
    simp [S, LinearMap.toMatrix_apply]
  have hS_symm : S.IsSymm := by
    ext i j
    have h1 : inner ℝ (K.starProjection (EuclideanSpace.basisFun (Fin n) ℝ j)) (EuclideanSpace.basisFun (Fin n) ℝ i) =
        inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ j) (K.starProjection (EuclideanSpace.basisFun (Fin n) ℝ i)) :=
      Submodule.inner_starProjection_left_eq_right K _ _
    change S j i = S i j
    rw [hrep j i, hrep i j]
    have hL : inner ℝ (K.starProjection (EuclideanSpace.basisFun (Fin n) ℝ j)) (EuclideanSpace.basisFun (Fin n) ℝ i) =
        (K.starProjection (EuclideanSpace.basisFun (Fin n) ℝ j)).ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single i]
      · simp [EuclideanSpace.basisFun_apply]
      · intro k _ hk; simp [EuclideanSpace.basisFun_apply, hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ j) (K.starProjection (EuclideanSpace.basisFun (Fin n) ℝ i)) =
        (K.starProjection (EuclideanSpace.basisFun (Fin n) ℝ i)).ofLp j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single j]
      · simp [EuclideanSpace.basisFun_apply]
      · intro k _ hk; simp [EuclideanSpace.basisFun_apply, hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR] at h1
    exact h1.symm
  have hSv : ∀ x : Fin n → ℝ, S.mulVec x = (K.starProjection ((EuclideanSpace.equiv (Fin n) ℝ).symm x)).ofLp := by
    intro x; ext i
    let xE : E := (EuclideanSpace.equiv (Fin n) ℝ).symm x
    have hx_eq : xE = ∑ k : Fin n, x k • (EuclideanSpace.basisFun (Fin n) ℝ k) := by
      ext k; simp [xE, EuclideanSpace.basisFun_apply, Pi.single_apply]
    change (∑ k : Fin n, S i k * x k) = (pK xE).ofLp i
    rw [hx_eq, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]; change S i k * x k = x k * (pK (EuclideanSpace.basisFun (Fin n) ℝ k)).ofLp i
    rw [hrep i k, mul_comm]
  have hS_det : IsUnit (A + S * C).det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [add_mulVec, ← mulVec_mulVec] at hv0
    let cvE : E := (EuclideanSpace.equiv (Fin n) ℝ).symm (C.mulVec v)
    let wE : E := K.starProjection cvE
    have hSCv : S.mulVec (C.mulVec v) = wE.ofLp := hSv (C.mulVec v)
    have hwK : wE ∈ K := Submodule.starProjection_apply_mem K cvE
    have hATw : Aᵀ.mulVec wE.ofLp = 0 := congr_arg WithLp.ofLp (LinearMap.mem_ker.mp hwK)
    have hAv_eq : A.mulVec v = -wE.ofLp := eq_neg_of_add_eq_zero_left (by rwa [hSCv] at hv0)
    have hAv_dot : dotProduct (A.mulVec v) (A.mulVec v) = 0 := by
      calc dotProduct (A.mulVec v) (A.mulVec v)
          = dotProduct (A.mulVec v) (-wE.ofLp) := by rw [← hAv_eq]
        _ = -(dotProduct (A.mulVec v) wE.ofLp) := dotProduct_neg _ _
        _ = -(dotProduct wE.ofLp (A.mulVec v)) := by rw [dotProduct_comm]
        _ = -(dotProduct (vecMul wE.ofLp A) v) := by rw [dotProduct_mulVec]
        _ = -(dotProduct (Aᵀ.mulVec wE.ofLp) v) := by rw [mulVec_transpose]
        _ = 0 := by rw [hATw, zero_dotProduct, neg_zero]
    have hAv : A.mulVec v = 0 := by
      ext i
      have hsum0 : ∑ k : Fin n, (A.mulVec v k) ^ 2 = 0 := by simpa [dotProduct, sq] using hAv_dot
      have hmem : (A.mulVec v i) ^ 2 = 0 :=
        le_antisymm (hsum0 ▸ Finset.single_le_sum (fun k _ => sq_nonneg (A.mulVec v k)) (Finset.mem_univ i))
          (sq_nonneg _)
      exact sq_eq_zero_iff.mp hmem
    have hATcv : Aᵀ.mulVec (C.mulVec v) = 0 := by
      rw [mulVec_mulVec, hAC, ← mulVec_mulVec, hAv, mulVec_zero]
    have hcvK : cvE ∈ K := by
      rw [LinearMap.mem_ker]; ext i; exact congr_fun hATcv i
    have hproj_self : wE = cvE := Submodule.starProjection_eq_self_iff.mpr hcvK
    have hCv : C.mulVec v = 0 := by
      have hw0 : wE.ofLp = 0 := by rw [← neg_eq_zero, ← hAv_eq, hAv]
      change cvE.ofLp = 0
      rw [← hproj_self, hw0]
    exact hv_ne (hrank v hAv hCv)
  exact ⟨S, hS_symm, hS_det⟩

private lemma main_proof (n : ℕ) (g : GL (Fin n ⊕ Fin n) ℝ) :
    g ∈ Subgroup.closure (shears n) ↔
      (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ∈ symplecticGroup (Fin n) ℝ := by
  constructor
  · intro hg
    let S : Subgroup (GL (Fin n ⊕ Fin n) ℝ) :=
      { carrier := {x | (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ∈ symplecticGroup (Fin n) ℝ}
        one_mem' := (symplecticGroup (Fin n) ℝ).one_mem
        mul_mem' := fun hx hy => (symplecticGroup (Fin n) ℝ).mul_mem hx hy
        inv_mem' := fun {x} hx => by
          show ((x⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ∈ symplecticGroup (Fin n) ℝ
          rw [SymplecticGroup.mem_iff]
          have hmul : (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * Matrix.J (Fin n) ℝ *
              (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ = Matrix.J (Fin n) ℝ := SymplecticGroup.mem_iff.mp hx
          have h1 : ((x⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
              (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = 1 := Units.inv_mul x
          have h2 : (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ *
              ((x⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ = 1 := by
            rw [← transpose_mul, h1, transpose_one]
          calc ((x⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
                  Matrix.J (Fin n) ℝ *
                  ((x⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ
              = ((x⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
                  ((x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * Matrix.J (Fin n) ℝ *
                    (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ) *
                  ((x⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ := by rw [hmul]
            _ = (((x⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
                    (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) * Matrix.J (Fin n) ℝ *
                  ((x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ *
                    ((x⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ) := by
                  simp only [mul_assoc]
            _ = Matrix.J (Fin n) ℝ := by rw [h1, h2, one_mul, mul_one] }
    exact (Subgroup.closure_le S).mpr (shears_subset_sp n) hg
  · intro hg
    let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := g
    have hAC : M.toBlocks₁₁ᵀ * M.toBlocks₂₁ = M.toBlocks₂₁ᵀ * M.toBlocks₁₁ := by
      have hM : fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ ∈ symplecticGroup (Fin n) ℝ := by
        rwa [fromBlocks_toBlocks]
      exact (SymplecticGroup.fromBlocks_mem_iff.mp hM).1
    have hrank : ∀ v : Fin n → ℝ, M.toBlocks₁₁.mulVec v = 0 → M.toBlocks₂₁.mulVec v = 0 → v = 0 := by
      intro v h1 h2
      have hMv : M.mulVec (Sum.elim v 0) = 0 := by
        rw [← fromBlocks_toBlocks M, fromBlocks_mulVec]
        ext i; cases i <;> simp [h1, h2, mulVec_zero]
      have hinv' : ((g⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * M = 1 := Units.inv_mul g
      have hv : Sum.elim v (0 : Fin n → ℝ) = 0 := by
        calc Sum.elim v 0 = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).mulVec (Sum.elim v 0) := (one_mulVec _).symm
          _ = ((g⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).mulVec (M.mulVec (Sum.elim v 0)) := by
                rw [← hinv', mulVec_mulVec]
          _ = 0 := by rw [hMv, mulVec_zero]
      ext i; exact congr_fun hv (Sum.inl i)
    obtain ⟨S, hS_symm, hdetA⟩ := exists_symm_unit_add_mul M.toBlocks₁₁ M.toBlocks₂₁ hAC hrank
    let g1 : GL (Fin n ⊕ Fin n) ℝ := U n S * g
    have hg1_sp : (g1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ∈ symplecticGroup (Fin n) ℝ :=
      (symplecticGroup (Fin n) ℝ).mul_mem (shears_subset_sp n (U n S) ⟨S, hS_symm, Or.inl rfl⟩) hg
    let Pmat := (g1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).toBlocks₁₁
    let B := (g1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).toBlocks₁₂
    let C := (g1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).toBlocks₂₁
    let D := (g1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).toBlocks₂₂
    have hPeq : Pmat = M.toBlocks₁₁ + S * M.toBlocks₂₁ := by
      change (fromBlocks 1 S 0 1 * M).toBlocks₁₁ = _
      rw [← fromBlocks_toBlocks M, fromBlocks_multiply]; simp
    have hPunit : IsUnit Pmat.det := hPeq ▸ hdetA
    let P : GL (Fin n) ℝ := ((Matrix.isUnit_iff_isUnit_det Pmat).mpr hPunit).unit
    have hg1t_sp : (g1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ ∈ symplecticGroup (Fin n) ℝ :=
      SymplecticGroup.mem_iff.mpr (by simpa only [transpose_transpose] using SymplecticGroup.mem_iff'.mp hg1_sp)
    have hsp1 := SymplecticGroup.fromBlocks_mem_iff.mp
      (by rwa [fromBlocks_toBlocks] : fromBlocks Pmat B C D ∈ symplecticGroup (Fin n) ℝ)
    have hsp1T := SymplecticGroup.fromBlocks_mem_iff.mp (by
      rw [← fromBlocks_transpose, fromBlocks_toBlocks]
      exact hg1t_sp : fromBlocks Pmatᵀ Cᵀ Bᵀ Dᵀ ∈ symplecticGroup (Fin n) ℝ)
    have hPC : Pmatᵀ * C = Cᵀ * Pmat := hsp1.1
    have hPB : Pmat * Bᵀ = B * Pmatᵀ := by simpa using hsp1T.1
    have hPD : Pmat * Dᵀ - B * Cᵀ = 1 := by simpa using hsp1T.2.2
    have hP1 : Pmat * Pmat⁻¹ = 1 := Matrix.mul_nonsing_inv Pmat hPunit
    have hP2 : Pmat⁻¹ * Pmat = 1 := Matrix.nonsing_inv_mul Pmat hPunit
    have hPt1 : Pmatᵀ * (Pmat⁻¹)ᵀ = 1 := by rw [← transpose_mul, hP2, transpose_one]
    have hPt2 : (Pmat⁻¹)ᵀ * Pmatᵀ = 1 := by rw [← transpose_mul, hP1, transpose_one]
    have hPinvB_symm : (Pmat⁻¹ * B).IsSymm := by
      rw [Matrix.IsSymm, transpose_mul]
      calc Bᵀ * (Pmat⁻¹)ᵀ = (Pmat⁻¹ * Pmat) * (Bᵀ * (Pmat⁻¹)ᵀ) := by rw [hP2, one_mul]
        _ = Pmat⁻¹ * (Pmat * Bᵀ) * (Pmat⁻¹)ᵀ := by simp only [mul_assoc]
        _ = Pmat⁻¹ * (B * Pmatᵀ) * (Pmat⁻¹)ᵀ := by rw [hPB]
        _ = Pmat⁻¹ * B * (Pmatᵀ * (Pmat⁻¹)ᵀ) := by simp only [mul_assoc]
        _ = Pmat⁻¹ * B := by rw [hPt1, mul_one]
    have hCPinv_symm : (C * Pmat⁻¹).IsSymm := by
      rw [Matrix.IsSymm, transpose_mul]
      calc (Pmat⁻¹)ᵀ * Cᵀ = ((Pmat⁻¹)ᵀ * Cᵀ) * (Pmat * Pmat⁻¹) := by rw [hP1, mul_one]
        _ = (Pmat⁻¹)ᵀ * (Cᵀ * Pmat) * Pmat⁻¹ := by simp only [mul_assoc]
        _ = (Pmat⁻¹)ᵀ * (Pmatᵀ * C) * Pmat⁻¹ := by rw [← hPC]
        _ = ((Pmat⁻¹)ᵀ * Pmatᵀ) * (C * Pmat⁻¹) := by simp only [mul_assoc]
        _ = C * Pmat⁻¹ := by rw [hPt2, one_mul]
    have hfactor : L n (-(C * Pmat⁻¹)) * g1 * U n (-(Pmat⁻¹ * B)) = diagGL P := by
      ext1
      change (fromBlocks 1 0 (-(C * Pmat⁻¹)) 1 * (g1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) *
          fromBlocks 1 (-(Pmat⁻¹ * B)) 0 1 = fromBlocks Pmat 0 0 (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ
      rw [← fromBlocks_toBlocks (g1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)]
      change (fromBlocks 1 0 (-(C * Pmat⁻¹)) 1 * fromBlocks Pmat B C D) *
          fromBlocks 1 (-(Pmat⁻¹ * B)) 0 1 = fromBlocks Pmat 0 0 (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ
      rw [fromBlocks_multiply, fromBlocks_multiply]
      have hinvP : (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) = Pmat⁻¹ := by
        have hPM : (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) * Pmat = 1 := Units.inv_mul P
        calc (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)
            = (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) * (Pmat * Pmat⁻¹) := by rw [hP1, mul_one]
          _ = ((↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) * Pmat) * Pmat⁻¹ := (mul_assoc _ _ _).symm
          _ = Pmat⁻¹ := by rw [hPM, one_mul]
      have hD_eq : D - C * Pmat⁻¹ * B = (Pmat⁻¹)ᵀ := by
        have h1 : (D - C * Pmat⁻¹ * B) * Pmatᵀ = 1 := by
          rw [sub_mul]
          have hDP : D * Pmatᵀ = 1 + C * Bᵀ := by
            calc D * Pmatᵀ = (Pmat * Dᵀ)ᵀ := by rw [transpose_mul, transpose_transpose]
              _ = (1 + B * Cᵀ)ᵀ := by rw [sub_eq_iff_eq_add.mp hPD]
              _ = 1 + C * Bᵀ := by rw [transpose_add, transpose_one, transpose_mul, transpose_transpose]
          have hCB : C * Pmat⁻¹ * B * Pmatᵀ = C * Bᵀ := by
            calc C * Pmat⁻¹ * B * Pmatᵀ = C * (Pmat⁻¹ * (B * Pmatᵀ)) := by simp only [mul_assoc]
              _ = C * (Pmat⁻¹ * (Pmat * Bᵀ)) := by rw [← hPB]
              _ = C * Bᵀ := by rw [← mul_assoc Pmat⁻¹ Pmat, hP2, one_mul]
          rw [hDP, hCB]; abel
        calc D - C * Pmat⁻¹ * B = (D - C * Pmat⁻¹ * B) * (Pmatᵀ * (Pmat⁻¹)ᵀ) := by rw [hPt1, mul_one]
          _ = ((D - C * Pmat⁻¹ * B) * Pmatᵀ) * (Pmat⁻¹)ᵀ := (mul_assoc _ _ _).symm
          _ = (Pmat⁻¹)ᵀ := by rw [h1, one_mul]
      simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero, neg_mul, mul_neg, hinvP]
      congr 1
      · rw [← mul_assoc, hP1, one_mul, neg_add_cancel]
      · rw [mul_assoc, hP2, mul_one, neg_add_cancel]
      · have hC0 : -(C * Pmat⁻¹ * Pmat) + C = 0 := by rw [mul_assoc, hP2, mul_one, neg_add_cancel]
        rw [hC0, zero_mul, neg_zero, zero_add]
        rw [sub_eq_add_neg] at hD_eq; simpa [add_comm] using hD_eq
    have hg1_eq : g1 = L n (C * Pmat⁻¹) * diagGL P * U n (Pmat⁻¹ * B) := by
      have hL1 : L n (C * Pmat⁻¹) * L n (-(C * Pmat⁻¹)) = 1 := by
        ext1; change fromBlocks 1 0 (C * Pmat⁻¹) 1 * fromBlocks 1 0 (-(C * Pmat⁻¹)) 1 = 1
        rw [fromBlocks_multiply]; simp [add_neg_cancel, fromBlocks_one]
      have hU1 : U n (-(Pmat⁻¹ * B)) * U n (Pmat⁻¹ * B) = 1 := by
        ext1; change fromBlocks 1 (-(Pmat⁻¹ * B)) 0 1 * fromBlocks 1 (Pmat⁻¹ * B) 0 1 = 1
        rw [fromBlocks_multiply]; simp [fromBlocks_one]
      calc g1 = (L n (C * Pmat⁻¹) * L n (-(C * Pmat⁻¹))) * g1 * (U n (-(Pmat⁻¹ * B)) * U n (Pmat⁻¹ * B)) := by
                rw [hL1, hU1, one_mul, mul_one]
        _ = L n (C * Pmat⁻¹) * (L n (-(C * Pmat⁻¹)) * g1 * U n (-(Pmat⁻¹ * B))) * U n (Pmat⁻¹ * B) := by
                simp only [mul_assoc]
        _ = L n (C * Pmat⁻¹) * diagGL P * U n (Pmat⁻¹ * B) := by rw [hfactor]
    have hg1_mem : g1 ∈ Subgroup.closure (shears n) := by
      rw [hg1_eq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (L_mem hCPinv_symm) (diagGL_mem_all P)) (U_mem hPinvB_symm)
    have hg_eq : g = U n (-S) * g1 := by
      simp [g1, ← mul_assoc]; ext1; simp [U, fromBlocks_multiply, fromBlocks_one]
    have hSneg : (-S).IsSymm := by rw [Matrix.IsSymm, transpose_neg, hS_symm.eq]
    rw [hg_eq]
    exact Subgroup.mul_mem _ (U_mem hSneg) hg1_mem

end OMA.P_mo_303008_c2

theorem OMA.solution : type_of% @OMA.S_mo_303008_c2.main :=
  OMA.P_mo_303008_c2.main_proof
