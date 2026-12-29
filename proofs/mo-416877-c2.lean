import OMAStatements.S_mo_416877_c2

namespace OMA.P_mo_416877_c2

open Matrix Polynomial BigOperators
open OMA.S_mo_416877_c2 (compound eigenvaluePowers)

private lemma pcard {n p : ℕ} (s : Set.powersetCard (Fin n) p) : s.1.card = p := s.2

private noncomputable def pEmb {n p : ℕ} (s : Set.powersetCard (Fin n) p) : Fin p ↪o Fin n :=
  s.1.orderEmbOfFin (pcard s)

private lemma pEmb_mem {n p : ℕ} (s : Set.powersetCard (Fin n) p) (k : Fin p) :
    pEmb s k ∈ s.1 :=
  Finset.orderEmbOfFin_mem s.1 (pcard s) k

private lemma mem_range_pEmb {n p : ℕ} {s : Set.powersetCard (Fin n) p} {x : Fin n} (hx : x ∈ s.1) :
    ∃ k : Fin p, pEmb s k = x := by
  have h : x ∈ Set.range (s.1.orderEmbOfFin (pcard s)) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  exact h

private lemma orderEmbOfFin_congr {n p : ℕ} {s t : Finset (Fin n)} (hs : s.card = p) (ht : t.card = p)
    (hst : s = t) (j : Fin p) :
    s.orderEmbOfFin hs j = t.orderEmbOfFin ht j := by
  subst hst; rfl

/-- Every injective map `Fin p → Fin n` factors uniquely as the increasing embedding of its image
composed with a permutation of `Fin p`. -/
private noncomputable def injEquivPowersetPerm (n p : ℕ) :
    Set.powersetCard (Fin n) p × Equiv.Perm (Fin p) ≃
      {f : Fin p → Fin n // Function.Injective f} where
  toFun uτ :=
    ⟨pEmb uτ.1 ∘ uτ.2, (pEmb uτ.1).injective.comp uτ.2.injective⟩
  invFun f :=
    let s : Finset (Fin n) := Finset.univ.image f.1
    let hs : s.card = p := by
      rw [Finset.card_image_of_injective _ f.2, Finset.card_fin]
    let e := s.orderIsoOfFin hs
    let τ_fun : Fin p → Fin p := fun i =>
      e.symm ⟨f.1 i, Finset.mem_image_of_mem f.1 (Finset.mem_univ i)⟩
    have hτ_inj : Function.Injective τ_fun := by
      intro i j hij
      have h1 : e (τ_fun i) = e (τ_fun j) := congrArg e hij
      simp only [τ_fun, OrderIso.apply_symm_apply, Subtype.mk.injEq] at h1
      exact f.2 h1
    (⟨s, hs⟩, Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj))
  left_inv uτ := by
    rcases uτ with ⟨u, τ⟩
    have hset : Finset.univ.image (pEmb u ∘ τ) = u.1 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨i, rfl⟩
        exact pEmb_mem u (τ i)
      · intro hx
        rcases mem_range_pEmb hx with ⟨j, rfl⟩
        exact ⟨τ.symm j, by simp⟩
    have hcard : (Finset.univ.image (pEmb u ∘ τ)).card = p := by
      rw [hset]; exact pcard u
    have h1 : (⟨Finset.univ.image (pEmb u ∘ τ), hcard⟩ : Set.powersetCard (Fin n) p) = u :=
      Subtype.ext hset
    refine Prod.ext h1 ?_
    ext i
    dsimp only [Equiv.ofBijective_apply]
    apply congrArg Fin.val
    apply (pEmb u).injective
    have heq := OrderIso.apply_symm_apply
      ((Finset.univ.image (pEmb u ∘ τ)).orderIsoOfFin hcard)
      ⟨pEmb u (τ i), Finset.mem_image_of_mem (pEmb u ∘ τ) (Finset.mem_univ i)⟩
    have hval : ((Finset.univ.image (pEmb u ∘ τ)).orderEmbOfFin hcard)
        (((Finset.univ.image (pEmb u ∘ τ)).orderIsoOfFin hcard).symm
          ⟨pEmb u (τ i), Finset.mem_image_of_mem (pEmb u ∘ τ) (Finset.mem_univ i)⟩) =
        pEmb u (τ i) :=
      congrArg Subtype.val heq
    calc pEmb u (((Finset.univ.image (pEmb u ∘ τ)).orderIsoOfFin hcard).symm
            ⟨pEmb u (τ i), Finset.mem_image_of_mem (pEmb u ∘ τ) (Finset.mem_univ i)⟩)
        = (Finset.univ.image (pEmb u ∘ τ)).orderEmbOfFin hcard
            (((Finset.univ.image (pEmb u ∘ τ)).orderIsoOfFin hcard).symm
              ⟨pEmb u (τ i), Finset.mem_image_of_mem (pEmb u ∘ τ) (Finset.mem_univ i)⟩) :=
          (orderEmbOfFin_congr hcard (pcard u) hset _).symm
      _ = pEmb u (τ i) := hval
  right_inv f := by
    apply Subtype.ext
    funext i
    simp only [Function.comp_apply, Equiv.ofBijective_apply, pEmb]
    have hcard : (Finset.univ.image f.1).card = p := by
      rw [Finset.card_image_of_injective _ f.2, Finset.card_fin]
    have heq := OrderIso.apply_symm_apply
      ((Finset.univ.image f.1).orderIsoOfFin hcard)
      ⟨f.1 i, Finset.mem_image_of_mem f.1 (Finset.mem_univ i)⟩
    exact congrArg Subtype.val heq

/-- Any injective `f : Fin p → Fin n` equals the increasing embedding of its image composed with
some permutation of `Fin p`. -/
private lemma exists_perm_of_injective {n p : ℕ} {f : Fin p → Fin n} (hf : Function.Injective f) :
    ∃ (s : Set.powersetCard (Fin n) p) (τ : Equiv.Perm (Fin p)),
      s.1 = Finset.univ.image f ∧ f = pEmb s ∘ τ := by
  let p' := (injEquivPowersetPerm n p).symm ⟨f, hf⟩
  have h := (injEquivPowersetPerm n p).apply_symm_apply ⟨f, hf⟩
  exact ⟨p'.1, p'.2, rfl, (congrArg Subtype.val h).symm⟩

private lemma det_eq_sum_col {K : Type*} [Field K] {p : ℕ} (M : Matrix (Fin p) (Fin p) K) :
    M.det = ∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i : Fin p, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  simp [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]

/-- Cauchy-Binet formula for rectangular matrices `A : p × n`, `B : n × p`. -/
private lemma det_mul_cauchy_binet {K : Type*} [Field K] {n p : ℕ}
    (A : Matrix (Fin p) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    (A * B).det = ∑ u : Set.powersetCard (Fin n) p,
      (A.submatrix id (pEmb u)).det * (B.submatrix (pEmb u) id).det := by
  calc
    (A * B).det
        = ∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ •
            ∏ i : Fin p, ∑ k : Fin n, A i k * B k (σ i) := by
          rw [det_eq_sum_col]
          simp [Matrix.mul_apply]
    _ = ∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ •
          ∑ f : Fin p → Fin n, ∏ i : Fin p, A i (f i) * B (f i) (σ i) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          congr 1
          exact Fintype.prod_sum (fun i k => A i k * B k (σ i))
    _ = ∑ f : Fin p → Fin n, (∏ i : Fin p, A i (f i)) *
          ∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i : Fin p, B (f i) (σ i) := by
          simp_rw [Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.prod_mul_distrib, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
          ring
    _ = ∑ f : Fin p → Fin n, (∏ i : Fin p, A i (f i)) * (B.submatrix f id).det := by
          refine Finset.sum_congr rfl fun f _ => ?_
          congr 1
          rw [det_eq_sum_col]
          simp [Matrix.submatrix_apply]
    _ = ∑ f ∈ Finset.univ.filter (fun g : Fin p → Fin n => Function.Injective g),
          (∏ i : Fin p, A i (f i)) * (B.submatrix f id).det := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro f _ hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          have hnot : ∃ i j : Fin p, i ≠ j ∧ f i = f j := by
            by_contra hall
            push Not at hall
            exact hf fun i j hij => by_contra fun hne => hall i j hne hij
          rcases hnot with ⟨i, j, hij, hfeq⟩
          have hdet : (B.submatrix f id).det = 0 :=
            Matrix.det_zero_of_row_eq hij (by ext k; simp [Matrix.submatrix_apply, hfeq])
          simp [hdet]
    _ = ∑ f : {g : Fin p → Fin n // Function.Injective g},
          (∏ i : Fin p, A i (f.1 i)) * (B.submatrix f.1 id).det := by
          exact Finset.sum_coe_sort (Finset.univ.filter fun g : Fin p → Fin n => Function.Injective g)
            (fun f => (∏ i : Fin p, A i (f i)) * (B.submatrix f id).det) |>.symm.trans (by
              refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun g => by simp) _ _ fun _ => rfl)
    _ = ∑ uτ : Set.powersetCard (Fin n) p × Equiv.Perm (Fin p),
          (∏ i : Fin p, A i ((pEmb uτ.1 ∘ uτ.2) i)) *
            (B.submatrix (pEmb uτ.1 ∘ uτ.2) id).det := by
          exact (Equiv.sum_comp (injEquivPowersetPerm n p)
            (fun f => (∏ i : Fin p, A i (f.1 i)) * (B.submatrix f.1 id).det)).symm
    _ = ∑ u : Set.powersetCard (Fin n) p,
          (∑ τ : Equiv.Perm (Fin p),
            Equiv.Perm.sign τ • ∏ i : Fin p, A i (pEmb u (τ i))) *
            (B.submatrix (pEmb u) id).det := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hperm : (B.submatrix (pEmb u ∘ τ) id).det =
              Equiv.Perm.sign τ • (B.submatrix (pEmb u) id).det := by
            rw [show B.submatrix (pEmb u ∘ τ) id = (B.submatrix (pEmb u) id).submatrix τ id from rfl,
              Matrix.det_permute, Units.smul_def, zsmul_eq_mul]
          rw [hperm, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
          simp only [Function.comp_apply]
          ring
    _ = ∑ u : Set.powersetCard (Fin n) p,
          (A.submatrix id (pEmb u)).det * (B.submatrix (pEmb u) id).det := by
          refine Finset.sum_congr rfl fun u _ => ?_
          congr 1
          rw [det_eq_sum_col]
          simp [Matrix.submatrix_apply]

/-- Multiplicativity of the `p`-th compound matrix (Cauchy-Binet). -/
private lemma compound_mul {K : Type*} [Field K] {n p : ℕ}
    (X Y : Matrix (Fin n) (Fin n) K) :
    compound p (X * Y) = compound p X * compound p Y := by
  ext s t
  simp only [compound, Matrix.mul_apply]
  have hsub : (X * Y).submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2) =
      X.submatrix (pEmb s) id * Y.submatrix id (pEmb t) := by
    ext i j; simp [Matrix.submatrix_apply, Matrix.mul_apply, pEmb]
  rw [hsub, det_mul_cauchy_binet]
  rfl

/-- The `p`-th compound matrix of the identity is the identity. -/
private lemma compound_one {K : Type*} [Field K] {n p : ℕ} :
    compound p (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext s t
  simp only [compound, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    have hsub : (1 : Matrix (Fin n) (Fin n) K).submatrix
        (s.1.orderEmbOfFin s.2) (s.1.orderEmbOfFin s.2) = 1 := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.one_apply]
    simp [hsub]
  · simp only [hst, ↓reduceIte]
    have hnsub : ¬ s.1 ⊆ t.1 := fun hsub =>
      hst (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [pcard s, pcard t])))
    rcases Finset.not_subset.mp hnsub with ⟨x, hxs, hxnt⟩
    rcases mem_range_pEmb hxs with ⟨i, hi⟩
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    simp only [Matrix.submatrix_apply, Matrix.one_apply, ite_eq_right_iff]
    intro heq
    have hxe : x = pEmb t j := hi.symm.trans heq
    exact absurd (hxe ▸ pEmb_mem t j) hxnt

/-- Updating a single column of the identity matrix gives determinant equal to that column's
diagonal entry. -/
private lemma det_one_updateCol {K : Type*} [Field K] {n : ℕ}
    (j : Fin n) (v : Fin n → K) :
    ((1 : Matrix (Fin n) (Fin n) K).updateCol j v).det = v j := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro σ _ hσ
    have hne : ∃ i : Fin n, i ≠ j ∧ σ i ≠ i := by
      by_contra hall
      push Not at hall
      apply hσ
      apply Equiv.ext
      intro i
      change σ i = i
      by_cases hij : i = j
      · subst hij
        by_contra hsj
        have hfix : σ (σ i) = σ i := hall (σ i) hsj
        exact hsj (σ.injective hfix)
      · exact hall i hij
    rcases hne with ⟨i, hij, hsi⟩
    have hzero : ((1 : Matrix (Fin n) (Fin n) K).updateCol j v) (σ i) i = 0 := by
      simp [hij, hsi]
    rw [Finset.prod_eq_zero (f := fun k => ((1 : Matrix (Fin n) (Fin n) K).updateCol j v) (σ k) k)
      (Finset.mem_univ i) hzero, smul_zero]
  · intro h1; exact absurd (Finset.mem_univ _) h1

/-- There exists a `p`-element subset containing `j` when `1 ≤ p ≤ n`. -/
private lemma exists_powersetCard_mem {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ n) (j : Fin n) :
    ∃ s : Set.powersetCard (Fin n) p, j ∈ s.1 := by
  have hcard : p - 1 ≤ (Finset.univ.erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]; omega
  rcases Finset.exists_subset_card_eq hcard with ⟨t, ht_sub, ht_card⟩
  have hjt : j ∉ t := fun h => (Finset.mem_erase.mp (ht_sub h)).1 rfl
  refine ⟨⟨insert j t, by
    change (insert j t).card = p
    rw [Finset.card_insert_of_notMem hjt, ht_card]; omega⟩,
    Finset.mem_insert_self j t⟩

/-- There exists a `(p - 1)`-element subset avoiding `r` and `q` when `1 ≤ p < n`. -/
private lemma exists_powersetCard_mem_not_mem {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    {r q : Fin n} (hrq : r ≠ q) :
    ∃ t : Finset (Fin n), t.card = p - 1 ∧ r ∉ t ∧ q ∉ t := by
  have hr_mem : r ∈ (Finset.univ : Finset (Fin n)).erase q :=
    Finset.mem_erase.mpr ⟨hrq, Finset.mem_univ r⟩
  have hcard : p - 1 ≤ ((Finset.univ.erase q).erase r).card := by
    rw [Finset.card_erase_of_mem hr_mem, Finset.card_erase_of_mem (Finset.mem_univ q),
      Finset.card_fin]
    omega
  rcases Finset.exists_subset_card_eq hcard with ⟨t, ht_sub, ht_card⟩
  refine ⟨t, ht_card, ?_, ?_⟩
  · intro hr; exact (Finset.mem_erase.mp (ht_sub hr)).1 rfl
  · intro hq; exact (Finset.mem_erase.mp (Finset.mem_erase.mp (ht_sub hq)).2).1 rfl

/-- If `compound p A` is invertible and `1 ≤ p ≤ n`, then `A` is invertible. -/
private lemma det_ne_zero_of_compound_det_ne_zero {K : Type*} [Field K] {n p : ℕ}
    (hp1 : 1 ≤ p) (hpn : p ≤ n) {A : Matrix (Fin n) (Fin n) K}
    (hdet : (compound p A).det ≠ 0) : A.det ≠ 0 := by
  intro hA0
  have hex : ∃ v : Fin n → K, v ≠ 0 ∧ A.mulVec v = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hA0
  rcases hex with ⟨v, hv0, hAv⟩
  have hne : ∃ j : Fin n, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv0 (funext hall)
  rcases hne with ⟨j, hvj⟩
  let P : Matrix (Fin n) (Fin n) K := (1 : Matrix (Fin n) (Fin n) K).updateCol j v
  have hPdet : P.det ≠ 0 := by
    rw [det_one_updateCol]; exact hvj
  have hPmul : compound p P * compound p P⁻¹ = 1 := by
    rw [← compound_mul, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hPdet), compound_one]
  have hcPdet : (compound p P).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hPmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  rcases exists_powersetCard_mem hp1 hpn j with ⟨s, hjs⟩
  rcases mem_range_pEmb hjs with ⟨col, hcol⟩
  have hcAP0 : (compound p (A * P)).det = 0 := by
    refine Matrix.det_eq_zero_of_column_eq_zero s fun r => ?_
    simp only [compound]
    refine Matrix.det_eq_zero_of_column_eq_zero col fun row => ?_
    have hcol' : s.1.orderEmbOfFin s.2 col = j := hcol
    simp only [Matrix.submatrix_apply, hcol', Matrix.mul_apply, P, Matrix.updateCol_self]
    exact congrFun hAv (r.1.orderEmbOfFin r.2 row)
  rw [compound_mul, Matrix.det_mul] at hcAP0
  exact (mul_eq_zero.mp hcAP0).elim hdet hcPdet

/-- If `compound p M = 1` and `1 ≤ p < n`, then `M` is a scalar multiple of `1` by a `p`-th root
of unity. -/
private lemma eq_smul_one_of_compound_eq_one {K : Type*} [Field K] {n p : ℕ}
    (hp1 : 1 ≤ p) (hpn : p < n) {M : Matrix (Fin n) (Fin n) K}
    (hM : compound p M = 1) :
    ∃ c : K, M = c • 1 ∧ c ^ p = 1 := by
  have hdiag_zero : ∀ r q : Fin n, r ≠ q → M r q = 0 := by
    intro r q hrq
    rcases exists_powersetCard_mem_not_mem hp1 hpn hrq with ⟨t, ht_card, hrt, hqt⟩
    let S : Finset (Fin n) := insert q t
    have hS : S.card = p := by rw [Finset.card_insert_of_notMem hqt, ht_card]; omega
    let S' : Set.powersetCard (Fin n) p := ⟨S, hS⟩
    let e := pEmb S'
    let C : Matrix (Fin p) (Fin p) K := M.submatrix e e
    let u : Fin p → K := fun l => M r (e l)
    have hCdet : C.det = 1 := by
      have := congrFun (congrFun hM S') S'
      simpa [compound, Matrix.one_apply, C, e, pEmb] using this
    have hC_upd : ∀ k : Fin p, (C.updateRow k u).det = 0 := by
      intro k
      have hrS : r ∉ S := by
        simp [S, Finset.mem_insert, hrq, hrt]
      have hupd_eq : C.updateRow k u = M.submatrix (Function.update e k r) e := by
        ext i j
        by_cases hik : i = k
        · subst hik; simp [u, Matrix.submatrix_apply]
        · simp [hik, C, Matrix.submatrix_apply]
      have hinj : Function.Injective (Function.update e k r) := by
        intro i j hij
        by_cases hi : i = k <;> by_cases hj : j = k
        · exact hi.trans hj.symm
        · subst hi; simp [hj] at hij
          exact absurd (hij ▸ pEmb_mem S' j) hrS
        · subst hj; simp [hi] at hij
          exact absurd (hij.symm ▸ pEmb_mem S' i) hrS
        · simp [hi, hj] at hij
          exact hij
      rcases exists_perm_of_injective hinj with ⟨R', τ, hRset, hfac⟩
      have hRS : R' ≠ S' := by
        intro hEq
        have hrR : r ∈ R'.1 := by
          rw [hRset]
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by simp⟩
        rw [show R'.1 = S from congrArg Subtype.val hEq] at hrR
        exact hrS hrR
      have hcomp0 : (M.submatrix (pEmb R') e).det = 0 := by
        have := congrFun (congrFun hM R') S'
        simpa [compound, Matrix.one_apply, hRS, pEmb, e] using this
      rw [hupd_eq, hfac,
        show M.submatrix (pEmb R' ∘ τ) e = (M.submatrix (pEmb R') e).submatrix τ id from rfl,
        Matrix.det_permute, hcomp0, mul_zero]
    have hcramer0 : Cᵀ.adjugate.mulVec u = 0 := by
      ext k
      rw [← Matrix.cramer_eq_adjugate_mulVec Cᵀ u, Matrix.cramer_apply]
      have htr : (Cᵀ.updateCol k u).det = (C.updateRow k u).det := by
        rw [← Matrix.det_transpose (Cᵀ.updateCol k u)]
        congr 1
        ext i j
        simp [Matrix.transpose_apply, Matrix.updateRow_apply, Matrix.updateCol_apply]
      rw [htr, hC_upd k]
      rfl
    have hu0 : u = 0 := by
      have hmul := congrArg (Cᵀ.mulVec) hcramer0
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.det_transpose,
        hCdet, one_smul, Matrix.one_mulVec] at hmul
      exact hmul
    rcases mem_range_pEmb (s := S') (Finset.mem_insert_self q t) with ⟨l, hl⟩
    have := congrFun hu0 l
    simpa [u, e, hl] using this
  have hM_diag : M = Matrix.diagonal (fun i => M i i) := by
    ext r q
    by_cases hrq : r = q
    · subst hrq; simp
    · simp [hrq, hdiag_zero r q hrq]
  have hprod_one : ∀ s : Set.powersetCard (Fin n) p, ∏ i ∈ s.1, M i i = 1 := by
    intro s
    have h1 := congrFun (congrFun hM s) s
    simp only [compound, Matrix.one_apply, ↓reduceIte] at h1
    rw [hM_diag] at h1
    have hsub : (Matrix.diagonal (fun i => M i i)).submatrix
        (s.1.orderEmbOfFin s.2) (s.1.orderEmbOfFin s.2) =
        Matrix.diagonal (fun k : Fin p => M (pEmb s k) (pEmb s k)) := by
      ext i j; simp [Matrix.submatrix_apply, Matrix.diagonal_apply, pEmb]
    rw [hsub, Matrix.det_diagonal] at h1
    rw [← h1]
    symm
    refine Finset.prod_bij (fun k _ => pEmb s k) ?_ ?_ ?_ ?_
    · intro k _; exact pEmb_mem s k
    · intro i _ j _ hij; exact (pEmb s).injective hij
    · intro x hx
      rcases mem_range_pEmb hx with ⟨k, hk⟩
      exact ⟨k, Finset.mem_univ k, hk⟩
    · intro k _; rfl
  let i0 : Fin n := ⟨0, by omega⟩
  let c : K := M i0 i0
  have hdiag_eq : ∀ q : Fin n, M q q = c := by
    intro q
    by_cases hq : q = i0
    · subst hq; rfl
    · rcases exists_powersetCard_mem_not_mem hp1 hpn (Ne.symm hq) with ⟨t, ht_card, hi0t, hqt⟩
      let S1 : Set.powersetCard (Fin n) p :=
        ⟨insert i0 t, by
          change (insert i0 t).card = p
          rw [Finset.card_insert_of_notMem hi0t, ht_card]; omega⟩
      let S2 : Set.powersetCard (Fin n) p :=
        ⟨insert q t, by
          change (insert q t).card = p
          rw [Finset.card_insert_of_notMem hqt, ht_card]; omega⟩
      have h1 : M i0 i0 * ∏ i ∈ t, M i i = 1 := by
        rw [← Finset.prod_insert (f := fun i => M i i) hi0t]; exact hprod_one S1
      have h2 : M q q * ∏ i ∈ t, M i i = 1 := by
        rw [← Finset.prod_insert (f := fun i => M i i) hqt]; exact hprod_one S2
      have hne : ∏ i ∈ t, M i i ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
      exact mul_right_cancel₀ hne (h2.trans h1.symm)
  refine ⟨c, ?_, ?_⟩
  · ext r q
    rw [hM_diag]
    by_cases hrq : r = q
    · subst hrq; simp [hdiag_eq r]
    · simp [hrq]
  · rcases exists_powersetCard_mem hp1 (le_of_lt hpn) i0 with ⟨s, _⟩
    have h1 := hprod_one s
    have h2 : ∏ i ∈ s.1, M i i = ∏ _i ∈ s.1, c := Finset.prod_congr rfl fun i _ => hdiag_eq i
    rw [h2, Finset.prod_const, pcard s] at h1
    exact h1

/-- Scaling a matrix over an algebraically closed field scales its characteristic polynomial roots. -/
private lemma charpoly_smul_roots {L : Type*} [Field L] [IsAlgClosed L] {n : ℕ}
    (c : L) (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) L) :
    (c • A).charpoly.roots = A.charpoly.roots.map (c * ·) := by
  let g : L[X] →+* L[X] := Polynomial.compRingHom (C c⁻¹ * X)
  have hcomp : (c • A).charpoly = C (c ^ n) * A.charpoly.comp (C c⁻¹ * X) := by
    have hmat : charmatrix (c • A) = C c • g.mapMatrix (charmatrix A) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [charmatrix_apply_eq, Matrix.smul_apply, RingHom.mapMatrix_apply,
          Matrix.map_apply, smul_eq_mul, g, Polynomial.coe_compRingHom, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ hc, map_one, one_mul]
      · simp only [charmatrix_apply_ne _ _ _ hij, Matrix.smul_apply, RingHom.mapMatrix_apply,
          Matrix.map_apply, smul_eq_mul, g, Polynomial.coe_compRingHom, Polynomial.neg_comp,
          Polynomial.C_comp, mul_neg, map_mul]
    rw [Matrix.charpoly, hmat, Matrix.det_smul, Fintype.card_fin, ← map_pow, ← RingHom.map_det]
    rfl
  have hsplits : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  have hAprod : A.charpoly = (A.charpoly.roots.map fun r => X - C r).prod := by
    have h := hsplits.eq_prod_roots
    rw [A.charpoly_monic.leadingCoeff, map_one, one_mul] at h
    exact h
  have hcard : A.charpoly.roots.card = n := by
    have hdeg := A.charpoly_natDegree_eq_dim
    rw [Fintype.card_fin] at hdeg
    rw [← hsplits.natDegree_eq_card_roots, hdeg]
  have hprod : (c • A).charpoly =
      ((A.charpoly.roots.map (c * ·)).map fun r => X - C r).prod := by
    have h1 : ∀ s : Multiset L, (s.map fun r => X - C r).prod.comp (C c⁻¹ * X) =
        (s.map fun r => C c⁻¹ * X - C r).prod := fun s => by
      change (Polynomial.compRingHom (C c⁻¹ * X)) (s.map fun r => X - C r).prod = _
      rw [map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun r _ => ?_
      simp [Polynomial.coe_compRingHom]
    have hcomp_s : A.charpoly.comp (C c⁻¹ * X) =
        (A.charpoly.roots.map fun r => C c⁻¹ * X - C r).prod := by
      have := congrArg (fun p : L[X] => p.comp (C c⁻¹ * X)) hAprod
      exact this.trans (h1 A.charpoly.roots)
    rw [hcomp, hcomp_s, show C (c ^ n) = C c ^ A.charpoly.roots.card from by rw [hcard, map_pow]]
    have h2 : C c ^ A.charpoly.roots.card = (A.charpoly.roots.map fun _ => C c).prod := by
      simp [Multiset.prod_replicate]
    rw [h2, ← Multiset.prod_map_mul]
    simp only [Multiset.map_map, Function.comp_apply]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    simp only [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

/-- A strictly monotone map `Fin n → Fin n` satisfies `i ≤ f i` and `f i ≤ i`, hence equals `id`. -/
private lemma strictMono_fin_le {n : ℕ} (f : Fin n → Fin n) (hf : StrictMono f) :
    ∀ k : ℕ, ∀ i : Fin n, n - 1 - i.val = k → (f i).val ≤ i.val
  | 0, i, hi => by have := (f i).isLt; omega
  | k + 1, i, hi => by
      have hlt : (f i).val < (f ⟨i.val + 1, by omega⟩).val :=
        hf (show i < ⟨i.val + 1, by omega⟩ from by change i.val < i.val + 1; omega)
      have hih : (f ⟨i.val + 1, by omega⟩).val ≤ i.val + 1 :=
        strictMono_fin_le f hf k ⟨i.val + 1, by omega⟩ (by dsimp; omega)
      omega

/-- The only `n`-element subset of `Fin n` is `Finset.univ`, whose increasing embedding is `id`. -/
private lemma orderEmbOfFin_univ_eq_id {n : ℕ} (s : Set.powersetCard (Fin n) n) :
    (s.1.orderEmbOfFin s.2 : Fin n → Fin n) = id := by
  have hmono : StrictMono (pEmb s) := (pEmb s).strictMono
  funext i
  exact le_antisymm
    (Fin.le_def.mpr (strictMono_fin_le (pEmb s) hmono (n - 1 - i.val) i rfl))
    (hmono.id_le i)

/-- Evaluation of the characteristic polynomial of a mapped diagonal matrix. -/
private lemma eval_charpoly_map_diagonal {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {n : ℕ} (d : Fin n → K) (x : L) :
    Polynomial.eval x ((Matrix.diagonal d).map f).charpoly = ∏ i : Fin n, (x - f (d i)) := by
  have hmap : (Matrix.diagonal d).map f = Matrix.diagonal (fun i => f (d i)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hmap, Matrix.charpoly_diagonal, Polynomial.eval_prod]
  simp

/-- Evaluation of the characteristic polynomial of a mapped identity matrix. -/
private lemma eval_charpoly_map_one {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {n : ℕ} (x : L) :
    Polynomial.eval x ((1 : Matrix (Fin n) (Fin n) K).map f).charpoly = (x - 1) ^ n := by
  have hmap : (1 : Matrix (Fin n) (Fin n) K).map f = 1 := by
    ext i j; by_cases h : i = j
    · subst h; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne h]
  rw [hmap, Matrix.charpoly_one, Fintype.card_fin]
  simp

end OMA.P_mo_416877_c2

open OMA.P_mo_416877_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_416877_c2.main := by
  constructor
  · intro K _ n p hp1 hpn A B hAdet hAB
    have hA_det : A.det ≠ 0 := det_ne_zero_of_compound_det_ne_zero hp1 (le_of_lt hpn) hAdet
    let M : Matrix (Fin n) (Fin n) K := A⁻¹ * B
    have hcompM : OMA.S_mo_416877_c2.compound p M = 1 := by
      have hinv : OMA.S_mo_416877_c2.compound p A⁻¹ * OMA.S_mo_416877_c2.compound p A = 1 := by
        rw [← compound_mul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA_det), compound_one]
      rw [show M = A⁻¹ * B from rfl, compound_mul, ← hAB, hinv]
    rcases eq_smul_one_of_compound_eq_one hp1 hpn hcompM with ⟨c, hMc, hcp⟩
    have hB : B = c • A := by
      have hmul : A * M = B := by
        simp [M, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA_det)]
      rw [← hmul, hMc, Matrix.mul_smul, Matrix.mul_one]
    simp only [OMA.S_mo_416877_c2.eigenvaluePowers, hB]
    let f : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
    have hmap : (c • A).map f = (f c) • (A.map f) := by
      ext i j; simp [Matrix.map_apply, Matrix.smul_apply, map_mul]
    have hfcp : (f c) ^ p = 1 := by rw [← map_pow, hcp, map_one]
    have hfcne : f c ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega : p ≠ 0)] at hfcp; exact zero_ne_one hfcp
    rw [hmap, charpoly_smul_roots (f c) hfcne (A.map f), Multiset.map_map]
    refine Multiset.map_congr rfl fun r _ => ?_
    simp only [Function.comp_apply, mul_pow, hfcp, one_mul]
  · intro n hn
    let A : Matrix (Fin n) (Fin n) ℚ := 1
    let d : Fin n → ℚ := fun i => if i.val = 0 then 2 else if i.val = 1 then 1 / 2 else 1
    let B : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal d
    have hBdet : B.det = 1 := by
      rw [Matrix.det_diagonal]
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i0)]
      have h1mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i0) d h1mem]
      have hrest : ∏ i ∈ (Finset.univ.erase i0).erase i1, d i = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hi1 : i.val ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hi0 : i.val ≠ 0 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        simp [d, hi0, hi1]
      rw [hrest, mul_one]
      norm_num [d, i0, i1]
    have hcomp_eq : ∀ (X : Matrix (Fin n) (Fin n) ℚ)
        (s t : Set.powersetCard (Fin n) n),
        OMA.S_mo_416877_c2.compound n X s t = X.det := by
      intro X s t
      simp only [OMA.S_mo_416877_c2.compound]
      have hs := orderEmbOfFin_univ_eq_id s
      have ht := orderEmbOfFin_univ_eq_id t
      have hsub : X.submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2) = X := by
        ext i j; simp [Matrix.submatrix_apply, congrFun hs i, congrFun ht j]
      rw [hsub]
    have hAB : OMA.S_mo_416877_c2.compound n A = OMA.S_mo_416877_c2.compound n B := by
      ext s t
      rw [hcomp_eq A s t, hcomp_eq B s t, hBdet]
      simp [A]
    have hAdet : (OMA.S_mo_416877_c2.compound n A).det ≠ 0 := by
      have hA1 : OMA.S_mo_416877_c2.compound n A = 1 := by
        ext s t
        rw [hcomp_eq A s t]
        have hst : s = t := Subtype.ext
          ((Finset.eq_univ_of_card s.1 (by rw [pcard s, Fintype.card_fin])).trans
            (Finset.eq_univ_of_card t.1 (by rw [pcard t, Fintype.card_fin])).symm)
        rw [Matrix.one_apply, if_pos hst]
        simp [A]
      rw [hA1, Matrix.det_one]
      exact one_ne_zero
    refine ⟨A, B, hAdet, hAB, ?_⟩
    intro heq
    let i0 : Fin n := ⟨0, by omega⟩
    let twoL : AlgebraicClosure ℚ := (2 : AlgebraicClosure ℚ)
    have hmemB : twoL ^ n ∈ OMA.S_mo_416877_c2.eigenvaluePowers n B := by
      simp only [OMA.S_mo_416877_c2.eigenvaluePowers, Multiset.mem_map]
      refine ⟨twoL, ?_, rfl⟩
      rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def]
      rw [eval_charpoly_map_diagonal]
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      simp [d, i0, twoL]
    have hmemA : twoL ^ n ∈ OMA.S_mo_416877_c2.eigenvaluePowers n A := heq ▸ hmemB
    simp only [OMA.S_mo_416877_c2.eigenvaluePowers, Multiset.mem_map] at hmemA
    rcases hmemA with ⟨r, hr, hrpow⟩
    have hr1 : r = 1 := by
      rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def] at hr
      rw [eval_charpoly_map_one] at hr
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr)
    rw [hr1, one_pow] at hrpow
    have hgt : (1 : ℕ) < 2 ^ n := by
      calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2eq : ((2 ^ n : ℕ) : AlgebraicClosure ℚ) = ((1 : ℕ) : AlgebraicClosure ℚ) := by
      simpa [twoL] using hrpow.symm
    exact absurd (Nat.cast_injective h2eq) (Nat.ne_of_gt hgt)
