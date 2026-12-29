import OMAStatements.S_mo_397297_c2

namespace OMA.P_mo_397297_c2

open Polynomial

private noncomputable def swapHom (F : Type*) [CommRing F] :
    Polynomial (Polynomial F) →+* Polynomial (Polynomial F) :=
  eval₂RingHom (mapRingHom C) (C X)

private lemma swapHom_C_map {F : Type*} [CommRing F] (p : Polynomial F) :
    swapHom F (p.map C) = C p := by
  have h : (swapHom F).comp (mapRingHom (C : F →+* Polynomial F)) = C := by
    apply Polynomial.ringHom_ext'
    · ext a; simp [swapHom]
    · simp [swapHom]
  exact congr_fun (congr_arg DFunLike.coe h) p

private lemma swapHom_C_X {F : Type*} [CommRing F] :
    swapHom F (C X) = X := by
  simp [swapHom]

private lemma swapHom_X {F : Type*} [CommRing F] :
    swapHom F X = C X := by
  simp [swapHom]

private lemma swapHom_C_C {F : Type*} [CommRing F] (a : F) :
    swapHom F (C (C a)) = C (C a) := by
  simp [swapHom]

private lemma swapHom_coeff_coeff {F : Type*} [CommRing F]
    (p : Polynomial (Polynomial F)) (i j : ℕ) :
    ((swapHom F p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    simp [map_add, ih1, ih2]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, swapHom_X]
    have hmap : swapHom F (C a) = a.map C := by simp [swapHom]
    rw [hmap, ← map_pow, mul_comm (map C a), Polynomial.coeff_C_mul, Polynomial.coeff_map,
      mul_comm (X ^ k), Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_mul_X_pow']
    by_cases h : j = k
    · subst h; simp
    · have hne : j - k ≠ 0 ∨ ¬ k ≤ j := by omega
      rcases hne with h1 | h2
      · simp [h, Polynomial.coeff_C_of_ne_zero h1]
      · simp [h, h2]

private noncomputable def minorMat {F : Type*} [CommRing F] {n : ℕ}
    (v : Fin n → F) (k : Fin n) : Matrix (Fin n) (Fin n) (Polynomial F) :=
  fun i j =>
    if i.castSucc = k.castSucc.succAbove j then
      X - C (v i ^ (k.castSucc.succAbove j).val)
    else
      -C (v i ^ (k.castSucc.succAbove j).val)

private lemma minorMat_det_natDegree_le {F : Type*} [CommRing F] {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → F) (k : Fin n) :
    (minorMat v k).det.natDegree ≤ n - 1 := by
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  dsimp only [Function.comp_apply]
  rw [Units.smul_def, zsmul_eq_mul]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hsign : ((↑(Equiv.Perm.sign σ) : ℤ) : Polynomial F).natDegree = 0 := by
    exact_mod_cast Polynomial.natDegree_intCast (Equiv.Perm.sign σ)
  rw [hsign, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  let jlast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hlast_val : k.castSucc.succAbove jlast = Fin.last n := by
    rw [Fin.succAbove_of_le_castSucc]
    · ext; simp [jlast]; omega
    · simp [Fin.le_def, jlast]; omega
  have hlast_deg : (minorMat v k (σ jlast) jlast).natDegree = 0 := by
    unfold minorMat
    rw [hlast_val]
    have hne : (σ jlast).castSucc ≠ Fin.last n := Fin.castSucc_ne_last _
    rw [if_neg hne, Polynomial.natDegree_neg, Polynomial.natDegree_C]
  have hother : ∀ j ∈ Finset.univ.erase jlast, (minorMat v k (σ j) j).natDegree ≤ 1 := by
    intro j _
    unfold minorMat
    split_ifs
    · refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [Polynomial.natDegree_C]
      exact max_le Polynomial.natDegree_X_le (Nat.zero_le 1)
    · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C]
      omega
  calc ∑ j : Fin n, (minorMat v k (σ j) j).natDegree
      = (minorMat v k (σ jlast) jlast).natDegree +
          ∑ j ∈ Finset.univ.erase jlast, (minorMat v k (σ j) j).natDegree := by
        symm
        exact Finset.add_sum_erase Finset.univ (fun j => (minorMat v k (σ j) j).natDegree)
          (Finset.mem_univ jlast)
    _ ≤ 0 + ∑ _j ∈ Finset.univ.erase jlast, 1 := by
        rw [hlast_deg]
        exact Nat.add_le_add_left (Finset.sum_le_sum hother) 0
    _ = n - 1 := by simp [jlast]

private lemma minorMat_zero_det_ne_zero_and_deg {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → F) (hv0 : v ⟨0, hn⟩ ≠ 0) :
    (minorMat v ⟨0, hn⟩).det ≠ 0 ∧ (minorMat v ⟨0, hn⟩).det.natDegree = n - 1 := by
  let k0 : Fin n := ⟨0, hn⟩
  let σ0 : Equiv.Perm (Fin n) :=
    { toFun := fun j => if h : j.val + 1 < n then ⟨j.val + 1, h⟩ else ⟨0, hn⟩
      invFun := fun i => if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else ⟨n - 1, by omega⟩
      left_inv := fun j => by
        by_cases h : j.val + 1 < n
        · ext; simp [h]
        · have hj : j.val = n - 1 := by omega
          have hnot : ¬ (n - 1 + 1 < n) := by omega
          ext; simp [hj, hnot]
      right_inv := fun i => by
        by_cases h : 0 < i.val
        · have hlt : i.val - 1 + 1 < n := by omega
          ext; simp [h, hlt]; omega
        · have hi : i.val = 0 := by omega
          have hnot : ¬ (n - 1 + 1 < n) := by omega
          ext; simp [hi, hnot] }
  let jlast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hsucc : ∀ j : Fin n, k0.castSucc.succAbove j = j.succ := by
    intro j
    rw [Fin.succAbove_of_le_castSucc]
    simp [k0]
  have hentry_deg : ∀ (i j : Fin n),
      (minorMat v k0 i j).natDegree ≤ if i.val = j.val + 1 then 1 else 0 := by
    intro i j
    unfold minorMat
    rw [hsucc j]
    by_cases h : i.val = j.val + 1
    · have heq : i.castSucc = j.succ := by ext; exact h
      rw [if_pos heq, if_pos h]
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · have hne : i.castSucc ≠ j.succ := fun heq => h (congr_arg Fin.val heq)
      rw [if_neg hne, if_neg h]
      simp
  have hcoeff_σ : ∀ σ : Equiv.Perm (Fin n), σ ≠ σ0 →
      ((∏ j : Fin n, minorMat v k0 (σ j) j).coeff (n - 1)) = 0 := by
    intro σ hne
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hnotall : ∃ j : Fin n, j.val + 1 < n ∧ (σ j).val ≠ j.val + 1 := by
      by_contra hall
      push Not at hall
      apply hne
      apply Equiv.Perm.ext
      intro j
      by_cases h : j.val + 1 < n
      · ext; simp [σ0, h, hall j h]
      · have hj : j = jlast := by ext; simp [jlast]; omega
        have hσlast : (σ jlast).val = 0 := by
          by_contra hpos
          have hpos' : 0 < (σ jlast).val := Nat.pos_of_ne_zero hpos
          let j' : Fin n := ⟨(σ jlast).val - 1, by omega⟩
          have hj'lt : j'.val + 1 < n := by simp [j']; omega
          have hσj' : σ j' = σ jlast := by
            ext; rw [hall j' hj'lt]; simp [j']; omega
          have := σ.injective hσj'
          have : j'.val = jlast.val := congr_arg Fin.val this
          simp [j', jlast] at this
          omega
        ext; subst hj; simp [σ0, h, hσlast]
    obtain ⟨jbad, hjbad_lt, hjbad_ne⟩ := hnotall
    have hbad_ne_last : jbad ≠ jlast := by
      intro h; have := congr_arg Fin.val h; simp [jlast] at this; omega
    calc (∏ j : Fin n, minorMat v k0 (σ j) j).natDegree
        ≤ ∑ j : Fin n, (minorMat v k0 (σ j) j).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ j : Fin n, if (σ j).val = j.val + 1 then 1 else 0 :=
          Finset.sum_le_sum fun j _ => hentry_deg (σ j) j
      _ < n - 1 := by
          have hlast_zero : (if (σ jlast).val = jlast.val + 1 then 1 else 0) = 0 := by
            have : (σ jlast).val ≠ jlast.val + 1 := by simp [jlast]; omega
            simp [this]
          have hbad_zero : (if (σ jbad).val = jbad.val + 1 then 1 else 0) = 0 := by
            simp [hjbad_ne]
          have hmem : jbad ∈ Finset.univ.erase jlast :=
            Finset.mem_erase.mpr ⟨hbad_ne_last, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jlast), hlast_zero, zero_add]
          rw [← Finset.add_sum_erase _ _ hmem, hbad_zero, zero_add]
          calc ∑ j ∈ (Finset.univ.erase jlast).erase jbad,
                  (if (σ j).val = j.val + 1 then 1 else 0)
              ≤ ∑ _j ∈ (Finset.univ.erase jlast).erase jbad, 1 :=
                Finset.sum_le_sum fun j _ => by split_ifs <;> omega
            _ = n - 2 := by
                rw [Finset.sum_const, smul_eq_mul, mul_one,
                  Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin]
                omega
            _ < n - 1 := by omega
  have hprod_σ0 : (∏ j : Fin n, minorMat v k0 (σ0 j) j).coeff (n - 1) = -(v ⟨0, hn⟩ ^ n) := by
    let p_rest : Polynomial F := ∏ j ∈ Finset.univ.erase jlast, minorMat v k0 (σ0 j) j
    have hfac_monic : ∀ j ∈ Finset.univ.erase jlast, (minorMat v k0 (σ0 j) j).Monic := by
      intro j hj
      have hjne : j ≠ jlast := (Finset.mem_erase.mp hj).1
      have hlt : j.val + 1 < n := by
        have := j.isLt
        have : j.val ≠ n - 1 := fun heq => hjne (Fin.ext heq)
        omega
      have heq : (σ0 j).castSucc = j.succ := by ext; simp [σ0, hlt]
      unfold minorMat
      rw [hsucc j, if_pos heq]
      exact Polynomial.monic_X_sub_C _
    have hmonic_rest : p_rest.Monic := Polynomial.monic_prod_of_monic _ _ hfac_monic
    have hdeg_rest : p_rest.natDegree = n - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ hfac_monic]
      calc ∑ j ∈ Finset.univ.erase jlast, (minorMat v k0 (σ0 j) j).natDegree
          = ∑ _j ∈ Finset.univ.erase jlast, 1 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjne : j ≠ jlast := (Finset.mem_erase.mp hj).1
            have hlt : j.val + 1 < n := by
              have := j.isLt
              have : j.val ≠ n - 1 := fun heq => hjne (Fin.ext heq)
              omega
            have heq : (σ0 j).castSucc = j.succ := by ext; simp [σ0, hlt]
            unfold minorMat
            rw [hsucc j, if_pos heq]
            exact Polynomial.natDegree_X_sub_C _
        _ = n - 1 := by simp [jlast]
    have hlast_eq : minorMat v k0 (σ0 jlast) jlast = -C (v ⟨0, hn⟩ ^ n) := by
      have hnot : ¬ (jlast.val + 1 < n) := by simp [jlast]; omega
      have hσ0last : σ0 jlast = ⟨0, hn⟩ := by ext; simp [σ0, hnot]
      have hne : (σ0 jlast).castSucc ≠ jlast.succ := by
        rw [hσ0last]; intro heq; have := congr_arg Fin.val heq; simp [jlast] at this
      unfold minorMat
      rw [hsucc jlast, if_neg hne, hσ0last]
      have : jlast.succ.val = n := by simp [jlast]; omega
      rw [this]
    have hsplit : (∏ j : Fin n, minorMat v k0 (σ0 j) j) = (-C (v ⟨0, hn⟩ ^ n)) * p_rest := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jlast), hlast_eq]
    rw [hsplit, show -C (v ⟨0, hn⟩ ^ n) = C (-(v ⟨0, hn⟩ ^ n)) by simp,
      Polynomial.coeff_C_mul, ← hdeg_rest,
      show p_rest.coeff p_rest.natDegree = p_rest.leadingCoeff from rfl,
      hmonic_rest.leadingCoeff, mul_one]
  have hdet_coeff : (minorMat v k0).det.coeff (n - 1) ≠ 0 := by
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single σ0]
    · rw [Units.smul_def, zsmul_eq_mul]
      have : ((↑(Equiv.Perm.sign σ0) : ℤ) : Polynomial F) = C ((Equiv.Perm.sign σ0 : ℤ) : F) := by
        simp
      rw [this, Polynomial.coeff_C_mul, hprod_σ0]
      have hs : ((Equiv.Perm.sign σ0 : ℤ) : F) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ0) with h | h <;> simp [h]
      exact mul_ne_zero hs (neg_ne_zero.mpr (pow_ne_zero n hv0))
    · intro σ _ hne
      rw [Units.smul_def, zsmul_eq_mul]
      have : ((↑(Equiv.Perm.sign σ) : ℤ) : Polynomial F) = C ((Equiv.Perm.sign σ : ℤ) : F) := by
        simp
      rw [this, Polynomial.coeff_C_mul, hcoeff_σ σ hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ σ0) h
  have hne : (minorMat v k0).det ≠ 0 := fun hz => hdet_coeff (by rw [hz]; simp)
  have hge : n - 1 ≤ (minorMat v k0).det.natDegree :=
    Polynomial.le_natDegree_of_ne_zero hdet_coeff
  exact ⟨hne, le_antisymm (minorMat_det_natDegree_le hn v k0) hge⟩

private lemma charpoly_vandermonde_snoc_eq {F : Type*} [CommRing F] {n : ℕ} (v : Fin n → F) :
    (Matrix.vandermonde (Fin.snoc (fun i : Fin n => (C (v i) : Polynomial F)) X)).charpoly =
      (X - C (X ^ n)) * ((Matrix.vandermonde v).charpoly.map C) +
      ∑ k : Fin n,
        (-1 : Polynomial (Polynomial F)) ^ (n + k.val + 1) * C (X ^ k.val) *
          ((minorMat v k).det.map C) := by
  let φ : Polynomial F →+* Polynomial (Polynomial F) := mapRingHom C
  have hmap_eq : ∀ p : Polynomial F, φ p = p.map C := fun _ => rfl
  let v' : Fin (n + 1) → Polynomial F := Fin.snoc (fun i : Fin n => C (v i)) X
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial F) := Matrix.vandermonde v'
  have hM_last : ∀ j : Fin (n + 1), M (Fin.last n) j = X ^ j.val := by
    intro j
    dsimp only [M, v']
    rw [Matrix.vandermonde_apply, Fin.snoc_last]
  have hM_cast : ∀ (i : Fin n) (j : Fin (n + 1)), M i.castSucc j = C (v i ^ j.val) := by
    intro i j
    dsimp only [M, v']
    rw [Matrix.vandermonde_apply, Fin.snoc_castSucc, map_pow]
  have hchar : M.charpoly = (Matrix.charmatrix M).det := rfl
  rw [show (Matrix.vandermonde (Fin.snoc (fun i : Fin n => (C (v i) : Polynomial F)) X)) = M from rfl,
    hchar, Matrix.det_succ_row (Matrix.charmatrix M) (Fin.last n), Fin.sum_univ_castSucc,
    add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hentry : Matrix.charmatrix M (Fin.last n) (Fin.last n) = X - C (X ^ n) := by
      rw [Matrix.charmatrix_apply_eq, hM_last, Fin.val_last]
    have hsign : (-1 : Polynomial (Polynomial F)) ^ ((Fin.last n).val + (Fin.last n).val) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    have hsub : (Matrix.charmatrix M).submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
        (Matrix.charmatrix (Matrix.vandermonde v)).map φ := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.submatrix_apply, Matrix.map_apply, Fin.succAbove_last]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, hM_cast,
          Fin.val_castSucc, Matrix.vandermonde_apply, hmap_eq, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_C]
      · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
        rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.charmatrix_apply_ne _ _ _ hij,
          hM_cast, Fin.val_castSucc, Matrix.vandermonde_apply, hmap_eq, Polynomial.map_neg,
          Polynomial.map_C]
    have hdet : ((Matrix.charmatrix (Matrix.vandermonde v)).map φ).det =
        (Matrix.vandermonde v).charpoly.map C := by
      change (φ.mapMatrix (Matrix.charmatrix (Matrix.vandermonde v))).det =
        φ (Matrix.charmatrix (Matrix.vandermonde v)).det
      exact (φ.map_det (Matrix.charmatrix (Matrix.vandermonde v))).symm
    rw [hsign, one_mul, hentry, hsub, hdet]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hentry : Matrix.charmatrix M (Fin.last n) k.castSucc =
        -(C (X ^ k.val) : Polynomial (Polynomial F)) := by
      have hne : Fin.last n ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, hM_last, Fin.val_castSucc]
    have hsub : (Matrix.charmatrix M).submatrix (Fin.last n).succAbove k.castSucc.succAbove =
        (minorMat v k).map φ := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.submatrix_apply, Matrix.map_apply, Fin.succAbove_last]
      unfold minorMat
      by_cases hij : i.castSucc = k.castSucc.succAbove j
      · rw [if_pos hij, hij, Matrix.charmatrix_apply_eq, ← hij, hM_cast,
          hmap_eq, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      · rw [if_neg hij, Matrix.charmatrix_apply_ne _ _ _ hij, hM_cast,
          hmap_eq, Polynomial.map_neg, Polynomial.map_C]
    have hdet : ((minorMat v k).map φ).det = (minorMat v k).det.map C := by
      change (φ.mapMatrix (minorMat v k)).det = φ (minorMat v k).det
      exact (φ.map_det (minorMat v k)).symm
    rw [hentry, hsub, hdet, Fin.val_last, Fin.val_castSucc, pow_succ]
    ring

private lemma coeff_signed_C_mul_X_pow {F : Type*} [CommRing F]
    (m k i : ℕ) (d : Polynomial F) :
    ((-1 : Polynomial (Polynomial F)) ^ m * X ^ k * C d).coeff i =
      if i = k then (-1 : Polynomial F) ^ m * d else 0 := by
  have heq : (-1 : Polynomial (Polynomial F)) ^ m * X ^ k * C d =
      C ((-1 : Polynomial F) ^ m * d) * X ^ k := by
    rw [map_mul, map_pow, map_neg, map_one]
    ring
  rw [heq, Polynomial.coeff_C_mul_X_pow]

private lemma irred_vandermonde_snoc {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → F) (hv0 : v ⟨0, hn⟩ ≠ 0)
    (hP : Irreducible (Matrix.vandermonde v).charpoly) :
    Irreducible
      (Matrix.vandermonde (Fin.snoc (fun i : Fin n => (C (v i) : Polynomial F)) X)).charpoly := by
  let P : Polynomial F := (Matrix.vandermonde v).charpoly
  let Q : Polynomial (Polynomial F) :=
    (Matrix.vandermonde (Fin.snoc (fun i : Fin n => (C (v i) : Polynomial F)) X)).charpoly
  have hP_monic : P.Monic := Matrix.charpoly_monic _
  have hP_deg : P.natDegree = n := by
    simp [P, Matrix.charpoly_natDegree_eq_dim]
  have hQ_monic : Q.Monic := Matrix.charpoly_monic _
  have hQ_deg : Q.natDegree = n + 1 := by
    simp [Q, Matrix.charpoly_natDegree_eq_dim]
  have hQ_eq : Q = (X - C (X ^ n)) * (P.map C) +
      ∑ k : Fin n,
        (-1 : Polynomial (Polynomial F)) ^ (n + k.val + 1) * C (X ^ k.val) *
          ((minorMat v k).det.map C) :=
    charpoly_vandermonde_snoc_eq v
  let Qt : Polynomial (Polynomial F) := swapHom F Q
  have hQt_eq : Qt = (C X - X ^ n) * C P +
      ∑ k : Fin n,
        (-1 : Polynomial (Polynomial F)) ^ (n + k.val + 1) * X ^ k.val *
          C (minorMat v k).det := by
    dsimp [Qt]
    rw [hQ_eq]
    simp only [map_add, map_mul, map_sub, map_sum, map_pow, map_neg, map_one,
      swapHom_X, swapHom_C_X, swapHom_C_map]
  have hQt_coeff_gt : ∀ i, n < i → Qt.coeff i = 0 := by
    intro i hi
    rw [hQt_eq, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    have h1 : ((C X - X ^ n) * C P).coeff i = 0 := by
      rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_C_of_ne_zero (by omega : i ≠ 0),
        Polynomial.coeff_X_pow, if_neg (by omega : i ≠ n), sub_zero, mul_zero]
    have h2 : ∑ k : Fin n,
        ((-1 : Polynomial (Polynomial F)) ^ (n + k.val + 1) * X ^ k.val *
          C (minorMat v k).det).coeff i = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [coeff_signed_C_mul_X_pow, if_neg (by omega : i ≠ k.val)]
    rw [h1, h2, add_zero]
  have hQt_coeff_n : Qt.coeff n = -P := by
    rw [hQt_eq, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    have h1 : ((C X - X ^ n) * C P).coeff n = -P := by
      rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_C_of_ne_zero (by omega : n ≠ 0),
        Polynomial.coeff_X_pow, if_pos rfl, zero_sub, mul_neg_one]
    have h2 : ∑ k : Fin n,
        ((-1 : Polynomial (Polynomial F)) ^ (n + k.val + 1) * X ^ k.val *
          C (minorMat v k).det).coeff n = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [coeff_signed_C_mul_X_pow, if_neg (by omega : n ≠ k.val)]
    rw [h1, h2, add_zero]
  have hQt_deg : Qt.natDegree = n := by
    refine le_antisymm ?_ ?_
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hQt_coeff_gt
    · exact Polynomial.le_natDegree_of_ne_zero
        (by rw [hQt_coeff_n]; exact neg_ne_zero.mpr hP_monic.ne_zero)
  have hQt_lc : Qt.leadingCoeff = -P := by
    rw [Polynomial.leadingCoeff, hQt_deg, hQt_coeff_n]
  have hQt_coeff_zero : Qt.coeff 0 = X * P + (-1 : Polynomial F) ^ (n + 1) * (minorMat v ⟨0, hn⟩).det := by
    rw [hQt_eq, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    have h1 : ((C X - X ^ n) * C P).coeff 0 = X * P := by
      rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_C_zero, Polynomial.coeff_X_pow, if_neg (by omega : 0 ≠ n),
        sub_zero, mul_comm]
    have h2 : ∑ k : Fin n,
        ((-1 : Polynomial (Polynomial F)) ^ (n + k.val + 1) * X ^ k.val *
          C (minorMat v k).det).coeff 0 =
        (-1 : Polynomial F) ^ (n + 1) * (minorMat v ⟨0, hn⟩).det := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · rw [coeff_signed_C_mul_X_pow, if_pos rfl]
        simp
      · intro k _ hkne
        have hvalne : 0 ≠ k.val := fun h => hkne (Fin.ext h.symm)
        rw [coeff_signed_C_mul_X_pow, if_neg hvalne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
  have hD0 := minorMat_zero_det_ne_zero_and_deg hn v hv0
  have hnot_dvd_Qt0 : ¬ P ∣ Qt.coeff 0 := by
    intro hdvd
    rw [hQt_coeff_zero] at hdvd
    have h1 : P ∣ X * P := dvd_mul_left P X
    have h2 : P ∣ (-1 : Polynomial F) ^ (n + 1) * (minorMat v ⟨0, hn⟩).det :=
      (dvd_add_right h1).mp hdvd
    have hunit : IsUnit ((-1 : Polynomial F) ^ (n + 1)) := (isUnit_one.neg).pow _
    have h3 : P ∣ (minorMat v ⟨0, hn⟩).det := hunit.dvd_mul_left.mp h2
    have hle : P.natDegree ≤ (minorMat v ⟨0, hn⟩).det.natDegree :=
      Polynomial.natDegree_le_of_dvd h3 hD0.1
    rw [hP_deg, hD0.2] at hle
    exact absurd hle (by omega)
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    change Q.natDegree = 0 at h0
    omega
  · intro A B hAB
    have hAB_lc : A.leadingCoeff * B.leadingCoeff = 1 := by
      have := congr_arg Polynomial.leadingCoeff hAB
      rw [show (Matrix.vandermonde (Fin.snoc (fun i : Fin n => (C (v i) : Polynomial F)) X)).charpoly = Q from rfl,
        hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul] at this
      exact this.symm
    have hA_lc_unit : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hAB_lc⟩
    have hB_lc_unit : IsUnit B.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨A.leadingCoeff, mul_comm B.leadingCoeff A.leadingCoeff ▸ hAB_lc⟩
    have hA_ne : A ≠ 0 := fun hz => by simp [hz] at hA_lc_unit
    have hB_ne : B ≠ 0 := fun hz => by simp [hz] at hB_lc_unit
    have hdeg_sum : A.natDegree + B.natDegree = n + 1 := by
      rw [← Polynomial.natDegree_mul hA_ne hB_ne, ← hAB,
        show (Matrix.vandermonde (Fin.snoc (fun i : Fin n => (C (v i) : Polynomial F)) X)).charpoly = Q from rfl,
        hQ_deg]
    by_contra hneither
    push Not at hneither
    have hA_pos : 1 ≤ A.natDegree := by
      by_contra h0
      have h0' : A.natDegree = 0 := by omega
      have hA_eq : A = C A.leadingCoeff := by
        rw [Polynomial.leadingCoeff, h0']
        exact Polynomial.eq_C_of_natDegree_eq_zero h0'
      exact hneither.1 (hA_eq ▸ hA_lc_unit.map C)
    have hB_pos : 1 ≤ B.natDegree := by
      by_contra h0
      have h0' : B.natDegree = 0 := by omega
      have hB_eq : B = C B.leadingCoeff := by
        rw [Polynomial.leadingCoeff, h0']
        exact Polynomial.eq_C_of_natDegree_eq_zero h0'
      exact hneither.2 (hB_eq ▸ hB_lc_unit.map C)
    have hlin_case : ∀ (U V : Polynomial (Polynomial F)),
        Q = U * V →
        IsUnit U.leadingCoeff →
        1 ≤ U.natDegree →
        1 ≤ V.natDegree →
        U.natDegree + V.natDegree = n + 1 →
        Associated P (swapHom F V).leadingCoeff →
        False := by
      intro U V hUV hU_lc hU_pos hV_pos hUV_deg hVt_assoc
      have hV_ge : n ≤ V.natDegree := by
        have hlc_deg : (swapHom F V).leadingCoeff.natDegree = n := by
          rw [← hP_deg]
          exact Polynomial.natDegree_eq_of_degree_eq (by
            obtain ⟨u, hu⟩ := hVt_assoc
            rw [← hu]
            have hdu : (u : Polynomial F).degree = 0 :=
              Polynomial.degree_eq_zero_of_isUnit u.isUnit
            rw [Polynomial.degree_mul, hdu, add_zero])
        have hle_any : ∀ i, ((swapHom F V).coeff i).natDegree ≤ V.natDegree := fun i =>
          Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
            rw [swapHom_coeff_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hj,
              Polynomial.coeff_zero]
        calc n = (swapHom F V).leadingCoeff.natDegree := hlc_deg.symm
          _ = ((swapHom F V).coeff (swapHom F V).natDegree).natDegree := rfl
          _ ≤ V.natDegree := hle_any _
      have hU_deg1 : U.natDegree = 1 := by omega
      have hU_lc_deg0 : U.leadingCoeff.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hU_lc
      let c : F := U.leadingCoeff.coeff 0
      have hU_lc_eq : U.leadingCoeff = C c :=
        Polynomial.eq_C_of_natDegree_eq_zero hU_lc_deg0
      have hc_ne : c ≠ 0 := by
        intro hc0
        have : U.leadingCoeff = 0 := by rw [hU_lc_eq, hc0, map_zero]
        exact hU_lc.ne_zero this
      let lam : Polynomial F := -(C c⁻¹ * U.coeff 0)
      have hU_eq : U = C (C c) * (X - C lam) := by
        have h1 : U = C U.leadingCoeff * X + C (U.coeff 0) := by
          ext i
          cases i with
          | zero => simp
          | succ i =>
            cases i with
            | zero => simp [Polynomial.leadingCoeff, hU_deg1]
            | succ i =>
              have hgt : U.natDegree < i + 2 := by omega
              simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        rw [h1, hU_lc_eq]
        dsimp [lam]
        simp only [map_neg, map_mul, sub_neg_eq_add, mul_add]
        have hcc : C (C c) * C (C c⁻¹) = (1 : Polynomial (Polynomial F)) := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc_ne, map_one, map_one]
        rw [← mul_assoc, hcc, one_mul]
      have hQ_eval_lam : Q.eval lam = 0 := by
        rw [hUV, hU_eq]
        simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have heval_eq : (lam - X ^ n) * (P.comp lam) +
          ∑ k : Fin n, (-1 : Polynomial F) ^ (n + k.val + 1) * X ^ k.val *
            ((minorMat v k).det.comp lam) = 0 := by
        have hmap_eval : ∀ p : Polynomial F, (p.map C).eval lam = p.comp lam := by
          intro p
          rw [Polynomial.eval_map, Polynomial.comp_eq_aeval, Polynomial.aeval_def]
          rfl
        rw [hQ_eq] at hQ_eval_lam
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum,
          Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one, hmap_eval] at hQ_eval_lam
        exact hQ_eval_lam
      by_cases he0 : lam.natDegree = 0
      · let a : F := lam.coeff 0
        have hlam_eq : lam = C a := Polynomial.eq_C_of_natDegree_eq_zero he0
        have hUt_eq : swapHom F U = C (C c * (X - C a)) := by
          rw [hU_eq, hlam_eq]
          simp [map_mul, map_sub, swapHom_X, swapHom_C_C]
        have hUt_Vt : Qt = swapHom F U * swapHom F V := by
          dsimp [Qt]; rw [hUV, map_mul]
        have hdiv_lc : (X - C a) ∣ P := by
          have hd1 : C c * (X - C a) ∣ Qt.leadingCoeff := by
            rw [hUt_Vt, hUt_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
            exact dvd_mul_right _ _
          rw [hQt_lc] at hd1
          exact dvd_neg.mp (dvd_trans (dvd_mul_left _ _) hd1)
        by_cases hn1 : n = 1
        · subst hn1
          have hP1 : P = X - C (1 : F) := by
            simp [P, Matrix.vandermonde, Matrix.charpoly, Matrix.charmatrix]
          have ha1 : a = 1 := by
            have := Polynomial.dvd_iff_isRoot.mp (hP1 ▸ hdiv_lc)
            simp [Polynomial.IsRoot] at this
            exact sub_eq_zero.mp this
          have hD0_val : (minorMat v ⟨0, hn⟩).det = -C (v ⟨0, hn⟩) := by
            simp [minorMat]
          rw [hlam_eq, ha1, hP1, Fin.sum_univ_one] at heval_eq
          change (C (1 : F) - X ^ 1) * ((X - C (1 : F)).comp (C 1)) +
            (-1 : Polynomial F) ^ (1 + 0 + 1) * X ^ 0 *
              ((minorMat v ⟨0, hn⟩).det.comp (C 1)) = 0 at heval_eq
          rw [hD0_val] at heval_eq
          simp at heval_eq
          exact hv0 heval_eq
        · have hn2 : 2 ≤ n := by omega
          obtain ⟨q, hq⟩ := hdiv_lc
          rcases hP.isUnit_or_isUnit hq with hu | hq_unit
          · have := Polynomial.natDegree_eq_zero_of_isUnit hu
            rw [Polynomial.natDegree_X_sub_C] at this
            omega
          · have hq_deg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
            have hP_deg1 : P.natDegree = 1 := by
              rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hq_unit.ne_zero,
                Polynomial.natDegree_X_sub_C, hq_deg]
            omega
      · have he_pos : 1 ≤ lam.natDegree := Nat.pos_of_ne_zero he0
        set e := lam.natDegree
        have hlam_ne : lam ≠ 0 := fun hz => by
          have : e = 0 := by rw [show e = lam.natDegree from rfl, hz, Polynomial.natDegree_zero]
          exact he0 this
        have hPcomp_deg : (P.comp lam).natDegree = n * e := by
          rw [Polynomial.natDegree_comp, hP_deg]
        have hPcomp_ne : P.comp lam ≠ 0 := by
          intro hz
          have hlc_ne : (P.comp lam).leadingCoeff ≠ 0 := by
            rw [Polynomial.leadingCoeff_comp (Nat.pos_iff_ne_zero.mp he_pos),
              hP_monic.leadingCoeff, one_mul]
            exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hlam_ne)
          exact hlc_ne (by rw [hz, Polynomial.leadingCoeff_zero])
        have hterm1_deg : (lam * P.comp lam).natDegree = (n + 1) * e := by
          rw [Polynomial.natDegree_mul hlam_ne hPcomp_ne, hPcomp_deg]; ring
        have hterm2_deg : (X ^ n * P.comp lam).natDegree = n + n * e := by
          rw [Polynomial.natDegree_mul (pow_ne_zero n Polynomial.X_ne_zero) hPcomp_ne,
            Polynomial.natDegree_X_pow, hPcomp_deg]
        let S : Polynomial F :=
          ∑ k : Fin n, (-1 : Polynomial F) ^ (n + k.val + 1) * X ^ k.val *
            ((minorMat v k).det.comp lam)
        have hS_deg : S.natDegree ≤ (n - 1) + (n - 1) * e := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun k _ => ?_⟩
          refine (Polynomial.natDegree_mul_le).trans ?_
          have hk1 : ((-1 : Polynomial F) ^ (n + k.val + 1) * X ^ k.val).natDegree ≤ n - 1 := by
            refine (Polynomial.natDegree_mul_le).trans ?_
            have hsign : ((-1 : Polynomial F) ^ (n + k.val + 1)).natDegree = 0 := by
              rcases Nat.even_or_odd (n + k.val + 1) with hev | hod
              · rw [hev.neg_one_pow]; simp
              · rw [hod.neg_one_pow]; simp
            rw [hsign, zero_add, Polynomial.natDegree_X_pow]
            omega
          have hk2 : ((minorMat v k).det.comp lam).natDegree ≤ (n - 1) * e := by
            rw [Polynomial.natDegree_comp]
            exact Nat.mul_le_mul_right e (minorMat_det_natDegree_le hn v k)
          exact add_le_add hk1 hk2
        have hrel : lam * P.comp lam - X ^ n * P.comp lam + S = 0 := by
          simpa [S, sub_mul] using heval_eq
        have he_eq_n : e = n := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hbig : X ^ n * P.comp lam = lam * P.comp lam + S := by
              linear_combination -hrel
            have hle : (X ^ n * P.comp lam).natDegree ≤
                max (lam * P.comp lam).natDegree S.natDegree := by
              rw [hbig]; exact Polynomial.natDegree_add_le _ _
            rw [hterm2_deg, hterm1_deg] at hle
            have h1 : (n + 1) * e < n + n * e := by
              have : (n + 1) * e = e + n * e := by ring
              omega
            have h2 : (n - 1) + (n - 1) * e < n + n * e :=
              Nat.add_lt_add_of_lt_of_le (by omega) (Nat.mul_le_mul_right e (by omega))
            omega
          · have hbig : lam * P.comp lam = X ^ n * P.comp lam - S := by
              linear_combination hrel
            have hle : (lam * P.comp lam).natDegree ≤
                max (X ^ n * P.comp lam).natDegree S.natDegree := by
              rw [hbig]; exact Polynomial.natDegree_sub_le _ _
            rw [hterm1_deg, hterm2_deg] at hle
            have h1 : n + n * e < (n + 1) * e := by
              have : (n + 1) * e = e + n * e := by ring
              omega
            have h2 : (n - 1) + (n - 1) * e < (n + 1) * e :=
              lt_trans (Nat.add_lt_add_of_lt_of_le (by omega) (Nat.mul_le_mul_right e (by omega))) h1
            omega
        have hUt_eq : swapHom F U = C (C c) * (C X - lam.map C) := by
          rw [hU_eq, map_mul, map_sub, swapHom_X, swapHom_C_C]
          congr 2
          simp [swapHom]
        have hUt_deg : (swapHom F U).natDegree = n := by
          rw [hUt_eq]
          have hlam_map_deg : (lam.map C).natDegree = n := by
            rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective]
            exact he_eq_n
          have hsub_deg : (C X - lam.map C).natDegree = n := by
            rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt]
            · exact hlam_map_deg
            · simp [hlam_map_deg]; omega
          rw [Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.mpr hc_ne), hsub_deg]
        have hUt_Vt : Qt = swapHom F U * swapHom F V := by
          dsimp [Qt]; rw [hUV, map_mul]
        have hUt_ne : swapHom F U ≠ 0 := fun hz => by
          rw [hz, zero_mul] at hUt_Vt
          have : Qt.natDegree = 0 := by rw [hUt_Vt]; simp
          omega
        have hVt_ne : swapHom F V ≠ 0 := fun hz => by
          rw [hz, mul_zero] at hUt_Vt
          have : Qt.natDegree = 0 := by rw [hUt_Vt]; simp
          omega
        have hVt_deg0 : (swapHom F V).natDegree = 0 := by
          have := congr_arg Polynomial.natDegree hUt_Vt
          rw [Polynomial.natDegree_mul hUt_ne hVt_ne, hQt_deg, hUt_deg] at this
          omega
        have hVt_eq : swapHom F V = C (swapHom F V).leadingCoeff := by
          rw [Polynomial.leadingCoeff, hVt_deg0]
          exact Polynomial.eq_C_of_natDegree_eq_zero hVt_deg0
        have hdiv_Qt0 : (swapHom F V).leadingCoeff ∣ Qt.coeff 0 := by
          rw [hUt_Vt, hVt_eq, mul_comm, Polynomial.coeff_C_mul, Polynomial.leadingCoeff_C]
          exact dvd_mul_right _ _
        exact hnot_dvd_Qt0 (dvd_trans hVt_assoc.dvd hdiv_Qt0)
    have hAB_t : Qt = swapHom F A * swapHom F B := by
      dsimp [Qt]
      rw [show Q = A * B from hAB, map_mul]
    have hlc_t : (swapHom F A).leadingCoeff * (swapHom F B).leadingCoeff = -P := by
      rw [← Polynomial.leadingCoeff_mul, ← hAB_t, hQt_lc]
    have hP_irred_neg : Irreducible (-P) :=
      Associated.irreducible ⟨-1, by simp [P]⟩ hP
    rcases hP_irred_neg.isUnit_or_isUnit hlc_t.symm with hAt_u | hBt_u
    · have hBt_assoc : Associated P (swapHom F B).leadingCoeff := by
        obtain ⟨u, hu⟩ := hAt_u
        refine ⟨-(u⁻¹), ?_⟩
        calc P * ↑(-(u⁻¹))
            = -P * ↑(u⁻¹) := by simp [mul_neg]
          _ = ((swapHom F A).leadingCoeff * (swapHom F B).leadingCoeff) * ↑(u⁻¹) := by
              rw [← hlc_t]
          _ = (swapHom F B).leadingCoeff * (↑u * ↑(u⁻¹)) := by rw [← hu]; ring
          _ = (swapHom F B).leadingCoeff := by simp
      exact hlin_case A B hAB hA_lc_unit hA_pos hB_pos hdeg_sum hBt_assoc
    · have hAt_assoc : Associated P (swapHom F A).leadingCoeff := by
        obtain ⟨u, hu⟩ := hBt_u
        refine ⟨-(u⁻¹), ?_⟩
        calc P * ↑(-(u⁻¹))
            = -P * ↑(u⁻¹) := by simp [mul_neg]
          _ = ((swapHom F A).leadingCoeff * (swapHom F B).leadingCoeff) * ↑(u⁻¹) := by
              rw [← hlc_t]
          _ = (swapHom F A).leadingCoeff * (↑u * ↑(u⁻¹)) := by rw [← hu]; ring
          _ = (swapHom F A).leadingCoeff := by simp
      exact hlin_case B A (hAB.trans (mul_comm A B)) hB_lc_unit hB_pos hA_pos
        (by omega) hAt_assoc

private lemma irred_of_monic_map_injective {S T : Type*} [CommRing S] [IsDomain S]
    [CommRing T] [IsDomain T] (f : S →+* T) (Q : Polynomial S)
    (hQ : Q.Monic) (hI : Irreducible (Q.map f)) : Irreducible Q := by
  refine ⟨?_, ?_⟩
  · intro hu
    exact hI.not_isUnit (hu.map (Polynomial.mapRingHom f))
  · intro A B hAB
    have hAB_lc : A.leadingCoeff * B.leadingCoeff = 1 := by
      have := congr_arg Polynomial.leadingCoeff hAB
      rw [hQ.leadingCoeff, Polynomial.leadingCoeff_mul] at this
      exact this.symm
    have hA_lc : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hAB_lc⟩
    have hB_lc : IsUnit B.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨A.leadingCoeff, mul_comm B.leadingCoeff A.leadingCoeff ▸ hAB_lc⟩
    have hmap : Q.map f = A.map f * B.map f := by
      rw [hAB, Polynomial.map_mul]
    rcases hI.isUnit_or_isUnit hmap with hAu | hBu
    · left
      have hdeg0 : (A.map f).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hAu
      have hne : f A.leadingCoeff ≠ 0 := (hA_lc.map f).ne_zero
      have hAdeg0 : A.natDegree = 0 := by
        rwa [Polynomial.natDegree_map_of_leadingCoeff_ne_zero f hne] at hdeg0
      have hAeq : A = C A.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hAdeg0]
        exact Polynomial.eq_C_of_natDegree_eq_zero hAdeg0
      exact hAeq ▸ hA_lc.map C
    · right
      have hdeg0 : (B.map f).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hBu
      have hne : f B.leadingCoeff ≠ 0 := (hB_lc.map f).ne_zero
      have hBdeg0 : B.natDegree = 0 := by
        rwa [Polynomial.natDegree_map_of_leadingCoeff_ne_zero f hne] at hdeg0
      have hBeq : B = C B.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hBdeg0]
        exact Polynomial.eq_C_of_natDegree_eq_zero hBdeg0
      exact hBeq ▸ hB_lc.map C

private theorem irred_genV (K : Type*) [Field K] :
    ∀ n : ℕ, 1 ≤ n →
      Irreducible
        (Matrix.vandermonde
          (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) K))).charpoly
  | 0, h => by omega
  | 1, _ => by
    refine (Matrix.charpoly_monic _).irreducible_of_degree_eq_one ?_
    rw [Matrix.charpoly_degree_eq_dim]
    simp
  | n + 2, _ => by
    have hn : 1 ≤ n + 1 := Nat.succ_pos n
    have hIH := irred_genV K (n + 1) hn
    let R := MvPolynomial (Fin (n + 1)) K
    let F := FractionRing R
    let ι : R →+* F := algebraMap R F
    let pR : Polynomial R :=
      (Matrix.vandermonde (fun i : Fin (n + 1) => (MvPolynomial.X i : R))).charpoly
    have hIH_F :
        Irreducible (Matrix.vandermonde (fun i : Fin (n + 1) => ι (MvPolynomial.X i))).charpoly := by
      have hmap_irred : Irreducible (pR.map ι) :=
        ((Matrix.charpoly_monic _).isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hIH
      have heq :
          (Matrix.vandermonde (fun i : Fin (n + 1) => ι (MvPolynomial.X i))).charpoly =
            pR.map ι := by
        dsimp [pR]
        rw [← Matrix.charpoly_map]
        congr 1; ext i j; simp [Matrix.vandermonde]
      exact heq ▸ hmap_irred
    have hv0 : ι (MvPolynomial.X ⟨0, hn⟩) ≠ 0 := by
      intro hz
      have h0 : (MvPolynomial.X (⟨0, hn⟩ : Fin (n + 1)) : R) = 0 :=
        IsFractionRing.injective R F (hz.trans (map_zero ι).symm)
      exact MvPolynomial.X_ne_zero (R := K) (⟨0, hn⟩ : Fin (n + 1)) h0
    have hsnoc_irred :=
      irred_vandermonde_snoc hn (fun i : Fin (n + 1) => ι (MvPolynomial.X i)) hv0 hIH_F
    let Q_R : Polynomial (Polynomial R) :=
      (Matrix.vandermonde
        (Fin.snoc (fun i : Fin (n + 1) => (C (MvPolynomial.X i) : Polynomial R)) X)).charpoly
    have hQ_map : Q_R.map (mapRingHom ι) =
        (Matrix.vandermonde
          (Fin.snoc (fun i : Fin (n + 1) => (C (ι (MvPolynomial.X i)) : Polynomial F)) X)).charpoly := by
      dsimp [Q_R]
      rw [← Matrix.charpoly_map]
      congr 1; ext i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [Matrix.vandermonde]
      · simp [Matrix.vandermonde]
    have hQ_R_irred : Irreducible Q_R :=
      irred_of_monic_map_injective (mapRingHom ι) Q_R (Matrix.charpoly_monic _)
        (hQ_map ▸ hsnoc_irred)
    let σ : Fin (n + 2) ≃ Fin (n + 2) :=
      { toFun := Fin.lastCases 0 Fin.succ
        invFun := Fin.cases (Fin.last (n + 1)) Fin.castSucc
        left_inv := Fin.lastCases (by simp) (fun i => by simp)
        right_inv := Fin.cases (by simp) (fun i => by simp) }
    let e : MvPolynomial (Fin (n + 2)) K ≃+* Polynomial R :=
      ((MvPolynomial.renameEquiv K σ).trans (MvPolynomial.finSuccEquiv K (n + 1))).toRingEquiv
    have he_map :
        ((Matrix.vandermonde
          (fun i : Fin (n + 2) => (MvPolynomial.X i : MvPolynomial (Fin (n + 2)) K))).charpoly).map
            e.toRingHom = Q_R := by
      dsimp [Q_R]
      rw [← Matrix.charpoly_map]
      congr 1
      refine Matrix.ext fun i j => ?_
      rw [Matrix.map_apply, Matrix.vandermonde_apply, Matrix.vandermonde_apply, map_pow]
      congr 1
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last, e, σ, AlgEquiv.coe_ringEquiv, RingHom.coe_coe,
          AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
          Equiv.coe_fn_mk, Fin.lastCases_last, MvPolynomial.finSuccEquiv_X_zero]
      · simp only [Fin.snoc_castSucc, e, σ, AlgEquiv.coe_ringEquiv, RingHom.coe_coe,
          AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
          Equiv.coe_fn_mk, Fin.lastCases_castSucc, MvPolynomial.finSuccEquiv_X_succ]
    have hmapped : Irreducible
        ((Polynomial.mapEquiv e)
          (Matrix.vandermonde
            (fun i : Fin (n + 2) => (MvPolynomial.X i : MvPolynomial (Fin (n + 2)) K))).charpoly) := by
      rw [show (Polynomial.mapEquiv e)
        (Matrix.vandermonde
          (fun i : Fin (n + 2) => (MvPolynomial.X i : MvPolynomial (Fin (n + 2)) K))).charpoly =
        ((Matrix.vandermonde
          (fun i : Fin (n + 2) => (MvPolynomial.X i : MvPolynomial (Fin (n + 2)) K))).charpoly).map
            e.toRingHom from rfl, he_map]
      exact hQ_R_irred
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e).toMulEquiv).mp hmapped

end OMA.P_mo_397297_c2

theorem OMA.solution : type_of% @OMA.S_mo_397297_c2.main := by
  intro K _ n hn
  let R := MvPolynomial (Fin n) K
  let F := FractionRing R
  let pR : Polynomial R :=
    (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : R))).charpoly
  have hgen : Irreducible pR := OMA.P_mo_397297_c2.irred_genV K n hn
  have hmap_irred : Irreducible (pR.map (algebraMap R F)) :=
    ((Matrix.charpoly_monic _).isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hgen
  have heq :
      (Matrix.vandermonde (fun i : Fin n => algebraMap R F (MvPolynomial.X i))).charpoly =
        pR.map (algebraMap R F) := by
    dsimp [pR]
    rw [← Matrix.charpoly_map]
    congr 1; ext i j; simp [Matrix.vandermonde]
  exact heq ▸ hmap_irred
