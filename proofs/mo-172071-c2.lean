import OMAStatements.S_mo_172071_c2

namespace OMA.P_mo_172071_c2

open OMA.S_mo_172071_c2 Polynomial
open scoped Kronecker Matrix

private lemma companion_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (N : ℕ) (P : R[X]) :
    (companion N P).map f = companion N (P.map f) := by
  ext i j
  simp only [Matrix.map_apply, companion, coeff_map]
  split_ifs <;> simp

private lemma kronSq_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (N : ℕ) (P : R[X]) :
    (kronSq N P).map f = kronSq N (P.map f) := by
  have h1 : (1 : Matrix (Fin N) (Fin N) R).map f = (1 : Matrix (Fin N) (Fin N) S) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hsub :
      (companion N P ⊗ₖ (1 : Matrix (Fin N) (Fin N) R) -
        (1 : Matrix (Fin N) (Fin N) R) ⊗ₖ companion N P).map f =
      companion N (P.map f) ⊗ₖ (1 : Matrix (Fin N) (Fin N) S) -
        (1 : Matrix (Fin N) (Fin N) S) ⊗ₖ companion N (P.map f) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [← companion_map f, ← h1]
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply, map_sub, map_mul]
  have hsq : ∀ (M : Matrix (Fin N × Fin N) (Fin N × Fin N) R),
      (M ^ 2).map f = (M.map f) ^ 2 := by
    intro M
    rw [sq, sq]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  rw [kronSq, kronSq, hsq, hsub]

private lemma discMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (N : ℕ) (P : R[X]) :
    (discMatrix N P).map f = discMatrix N (P.map f) := by
  ext p q
  simp only [Matrix.map_apply, discMatrix, map_sub, ← kronSq_map f]

private lemma kronSq_swap {R : Type*} [CommRing R] (N : ℕ) (P : R[X])
    (i j : Fin N × Fin N) :
    kronSq N P i.swap j.swap = kronSq N P i j := by
  set K : Matrix (Fin N × Fin N) (Fin N × Fin N) R :=
    companion N P ⊗ₖ (1 : Matrix (Fin N) (Fin N) R) -
      (1 : Matrix (Fin N) (Fin N) R) ⊗ₖ companion N P
  have hK : ∀ a b : Fin N × Fin N, K a.swap b.swap = -K a b := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [K, Prod.swap_prod_mk, Matrix.sub_apply, Matrix.kroneckerMap_apply, neg_sub]
    ring
  change (K ^ 2) i.swap j.swap = (K ^ 2) i j
  rw [sq, Matrix.mul_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change K i.swap k.swap * K k.swap j.swap = K i k * K k j
  rw [hK i k, hK k j, neg_mul_neg]

private lemma sum_pairs_add_swap {α : Type*} [AddCommMonoid α] {N : ℕ}
    (g : Fin N × Fin N → α) (hdiag : ∀ i : Fin N, g (i, i) = 0) :
    (∑ p : Pairs N, (g p.1 + g p.1.swap)) = ∑ i : Fin N × Fin N, g i := by
  classical
  have hsplit :
      (∑ i : Fin N × Fin N, g i) =
        (∑ i ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2), g i) +
        (∑ i ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1), g i) +
        (∑ i ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2), g i) := by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin N × Fin N => p.1 < p.2) g
    have h2 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun p : Fin N × Fin N => ¬p.1 < p.2))
      (fun p : Fin N × Fin N => p.2 < p.1) g
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    have hfilt1 :
        Finset.univ.filter (fun p : Fin N × Fin N => ¬p.1 < p.2 ∧ p.2 < p.1) =
          Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨not_lt.mpr h.le, h⟩⟩
    have hfilt2 :
        Finset.univ.filter (fun p : Fin N × Fin N => ¬p.1 < p.2 ∧ ¬p.2 < p.1) =
          Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.symm.le, h.le⟩⟩
    rw [hfilt1, hfilt2] at h2
    rw [← h1, ← h2, add_assoc]
  have hdiag0 : (∑ i ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2), g i) = 0 :=
    Finset.sum_eq_zero fun ⟨a, b⟩ h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      subst h; exact hdiag a
  have hlt :
      (∑ i ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2), g i) =
        ∑ p : Pairs N, g p.1 := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2))
      (p := fun p : Fin N × Fin N => p.1 < p.2) (fun _ => by simp)]
  have hgt :
      (∑ i ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1), g i) =
        ∑ p : Pairs N, g p.1.swap := by
    refine Finset.sum_bij (fun p hp => ⟨p.swap, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h
      have := congrArg Subtype.val h
      simpa using congrArg Prod.swap this
    · intro q _
      refine ⟨q.1.swap, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
        exact q.2
      · ext <;> simp
    · intro _ _; simp
  rw [hsplit, hdiag0, add_zero, hlt, hgt, Finset.sum_add_distrib]

private lemma prod_pairs_mul_swap {α : Type*} [CommMonoid α] {N : ℕ}
    (g : Fin N × Fin N → α) (hdiag : ∀ i : Fin N, g (i, i) = 1) :
    (∏ p : Pairs N, (g p.1 * g p.1.swap)) = ∏ i : Fin N × Fin N, g i := by
  have h := sum_pairs_add_swap (α := Additive α) (fun i => Additive.ofMul (g i))
    (fun i => by change Additive.ofMul (g (i, i)) = Additive.ofMul 1; rw [hdiag])
  exact Additive.ofMul.injective (by simpa [ofMul_mul, ofMul_prod] using h)

private def ext2 {R : Type*} [CommRing R] {N : ℕ} (M : Matrix (Fin N) (Fin N) R) :
    Matrix (Pairs N) (Pairs N) R :=
  fun p q => M p.1.1 q.1.1 * M p.1.2 q.1.2 - M p.1.1 q.1.2 * M p.1.2 q.1.1

private lemma ext2_one {R : Type*} [CommRing R] {N : ℕ} :
    ext2 (1 : Matrix (Fin N) (Fin N) R) = 1 := by
  ext p q
  simp only [ext2, Matrix.one_apply]
  by_cases h : p = q
  · subst h
    have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    simp [hne]
  · have hne : p.1 ≠ q.1 := fun he => h (Subtype.ext he)
    have hnswap : ¬(p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := by
      rintro ⟨h1, h2⟩
      exact lt_asymm p.2 (by simpa [h1, h2] using q.2)
    simp only [h, ↓reduceIte]
    by_cases h1 : p.1.1 = q.1.1
    · have h2 : p.1.2 ≠ q.1.2 := fun he => hne (Prod.ext h1 he)
      have h3 : p.1.2 ≠ q.1.1 := by rw [← h1]; exact ne_of_gt p.2
      simp [h1, h2, h3]
    · by_cases h2 : p.1.1 = q.1.2
      · have h3 : p.1.2 ≠ q.1.1 := fun he => hnswap ⟨h2, he⟩
        have h4 : q.1.2 ≠ q.1.1 := ne_of_gt q.2
        simp [h2, h3, h4]
      · simp [h1, h2]

private lemma ext2_mul {R : Type*} [CommRing R] {N : ℕ}
    (M L : Matrix (Fin N) (Fin N) R) :
    ext2 (M * L) = ext2 M * ext2 L := by
  ext p q
  rw [Matrix.mul_apply]
  have hsum := sum_pairs_add_swap
    (fun a : Fin N × Fin N =>
      M p.1.1 a.1 * M p.1.2 a.2 * (L a.1 q.1.1 * L a.2 q.1.2 - L a.1 q.1.2 * L a.2 q.1.1))
    (fun i => by ring)
  simp only [Prod.fst_swap, Prod.snd_swap] at hsum
  have hlhs :
      (∑ r : Pairs N, ext2 M p r * ext2 L r q) =
        ∑ a : Fin N × Fin N,
          M p.1.1 a.1 * M p.1.2 a.2 * (L a.1 q.1.1 * L a.2 q.1.2 - L a.1 q.1.2 * L a.2 q.1.1) := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [ext2]; ring
  rw [hlhs, Fintype.sum_prod_type]
  simp only [ext2, Matrix.mul_apply]
  have :
      ∀ a : Fin N,
        (∑ b : Fin N, M p.1.1 a * M p.1.2 b * (L a q.1.1 * L b q.1.2 - L a q.1.2 * L b q.1.1)) =
        (M p.1.1 a * L a q.1.1) * (∑ b : Fin N, M p.1.2 b * L b q.1.2) -
        (M p.1.1 a * L a q.1.2) * (∑ b : Fin N, M p.1.2 b * L b q.1.1) := by
    intro a
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]

private def alt {R : Type*} [CommRing R] {N : ℕ}
    (B : Matrix (Fin N × Fin N) (Fin N × Fin N) R) : Matrix (Pairs N) (Pairs N) R :=
  fun p q => B p.1 q.1 - B p.1.swap q.1

private lemma alt_conj {R : Type*} [CommRing R] {N : ℕ}
    (M L : Matrix (Fin N) (Fin N) R)
    (B : Matrix (Fin N × Fin N) (Fin N × Fin N) R)
    (hB : ∀ i j : Fin N × Fin N, B i.swap j.swap = B i j) :
    alt ((M ⊗ₖ M) * B * (L ⊗ₖ L)) = ext2 M * alt B * ext2 L := by
  ext p q
  simp only [alt, Matrix.mul_apply, Matrix.kroneckerMap_apply]
  have hlhs :
      ((∑ x : Fin N × Fin N, (∑ y : Fin N × Fin N, M p.1.1 y.1 * M p.1.2 y.2 * B y x) *
          (L x.1 q.1.1 * L x.2 q.1.2)) -
       (∑ x : Fin N × Fin N, (∑ y : Fin N × Fin N, M p.1.2 y.1 * M p.1.1 y.2 * B y x) *
          (L x.1 q.1.1 * L x.2 q.1.2))) =
      ∑ y : Fin N × Fin N, (M p.1.1 y.1 * M p.1.2 y.2 - M p.1.2 y.1 * M p.1.1 y.2) *
        (∑ x : Fin N × Fin N, B y x * (L x.1 q.1.1 * L x.2 q.1.2)) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul, ← Finset.sum_sub_distrib, ← sub_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have h1 :
      (∑ y : Fin N × Fin N, (M p.1.1 y.1 * M p.1.2 y.2 - M p.1.2 y.1 * M p.1.1 y.2) *
        (∑ x : Fin N × Fin N, B y x * (L x.1 q.1.1 * L x.2 q.1.2))) =
      ∑ r : Pairs N, ext2 M p r *
        (∑ x : Fin N × Fin N, (B r.1 x - B r.1.swap x) * (L x.1 q.1.1 * L x.2 q.1.2)) := by
    rw [← sum_pairs_add_swap
      (fun y : Fin N × Fin N => (M p.1.1 y.1 * M p.1.2 y.2 - M p.1.2 y.1 * M p.1.1 y.2) *
        (∑ x : Fin N × Fin N, B y x * (L x.1 q.1.1 * L x.2 q.1.2)))
      (fun i => by ring)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [ext2, Prod.fst_swap, Prod.snd_swap, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have h2 :
      ∀ r : Pairs N,
        (∑ x : Fin N × Fin N, (B r.1 x - B r.1.swap x) * (L x.1 q.1.1 * L x.2 q.1.2)) =
        ∑ s : Pairs N, (B r.1 s.1 - B r.1.swap s.1) * ext2 L s q := by
    intro r
    rw [← sum_pairs_add_swap
      (fun x : Fin N × Fin N => (B r.1 x - B r.1.swap x) * (L x.1 q.1.1 * L x.2 q.1.2))
      (fun i => by
        have := hB r.1 (i, i)
        simp only [Prod.swap_prod_mk] at this
        rw [this]; ring)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsw1 : B r.1 s.1.swap = B r.1.swap s.1 := by
      have := hB r.1.swap s.1; simpa using this
    have hsw2 : B r.1.swap s.1.swap = B r.1 s.1 := hB r.1 s.1
    rw [hsw1, hsw2]
    simp only [ext2, Prod.fst_swap, Prod.snd_swap]; ring
  calc
    (∑ x : Fin N × Fin N, (∑ y : Fin N × Fin N, M p.1.1 y.1 * M p.1.2 y.2 * B y x) *
        (L x.1 q.1.1 * L x.2 q.1.2)) -
      (∑ x : Fin N × Fin N, (∑ y : Fin N × Fin N, M p.1.2 y.1 * M p.1.1 y.2 * B y x) *
        (L x.1 q.1.1 * L x.2 q.1.2))
      = ∑ r : Pairs N, ext2 M p r *
          (∑ s : Pairs N, (B r.1 s.1 - B r.1.swap s.1) * ext2 L s q) := by
          rw [hlhs, h1]; exact Finset.sum_congr rfl fun r _ => by rw [h2 r]
    _ = ∑ s : Pairs N, (∑ r : Pairs N, ext2 M p r * (B r.1 s.1 - B r.1.swap s.1)) * ext2 L s q := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm

private lemma vandermonde_mul_companion {F : Type*} [CommRing F] {N : ℕ}
    (P : F[X]) (z : Fin N → F) (hM : P.Monic) (hd : P.natDegree = N)
    (hroot : ∀ j : Fin N, P.eval (z j) = 0) :
    Matrix.vandermonde z * companion N P = Matrix.diagonal z * Matrix.vandermonde z := by
  ext j k
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  simp only [Matrix.vandermonde_apply, companion]
  by_cases hk : (k : ℕ) + 1 = N
  · simp only [hk, ↓reduceIte, mul_neg, Finset.sum_neg_distrib]
    have hev : P.eval (z j) = ∑ i ∈ Finset.range (N + 1), P.coeff i * (z j) ^ i := by
      rw [eval_eq_sum_range, hd]
    rw [Finset.sum_range_succ, ← hd, hM.coeff_natDegree, one_mul, hd] at hev
    rw [← Fin.sum_univ_eq_sum_range (fun i => P.coeff i * (z j) ^ i)] at hev
    have hsum : (∑ i : Fin N, (z j) ^ (i : ℕ) * P.coeff i) = -(z j) ^ N := by
      have h0 := hroot j
      rw [hev] at h0
      have : (∑ i : Fin N, (z j) ^ (i : ℕ) * P.coeff i) =
          ∑ i : Fin N, P.coeff i * (z j) ^ (i : ℕ) :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this]
      exact eq_neg_of_add_eq_zero_left h0
    rw [hsum, neg_neg, show (z j) ^ N = (z j) ^ ((k : ℕ) + 1) by rw [hk], pow_succ']
  · simp only [hk, ↓reduceIte]
    have hlt : (k : ℕ) + 1 < N := Nat.lt_of_le_of_ne k.isLt hk
    let k' : Fin N := ⟨(k : ℕ) + 1, hlt⟩
    rw [Finset.sum_eq_single k']
    · simp [k', pow_succ']
    · intro i _ hi
      have hne : (i : ℕ) ≠ (k : ℕ) + 1 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ k')).elim

private lemma charpoly_discMatrix_of_injective {F : Type*} [Field F] {N : ℕ}
    (P : F[X]) (z : Fin N → F) (hM : P.Monic) (hd : P.natDegree = N)
    (hP : P = ∏ i : Fin N, (X - C (z i))) (hinj : Function.Injective z) :
    (discMatrix N P).charpoly = ∏ p : Pairs N, (X - C ((z p.1.1 - z p.1.2) ^ 2)) := by
  let V : Matrix (Fin N) (Fin N) F := Matrix.vandermonde z
  have hdet : IsUnit V.det := (Matrix.det_vandermonde_ne_zero_iff.mpr hinj).isUnit
  let L : Matrix (Fin N) (Fin N) F := V⁻¹
  have hVL : V * L = 1 := Matrix.mul_nonsing_inv V hdet
  have hLV : L * V = 1 := Matrix.nonsing_inv_mul V hdet
  have hroot : ∀ j : Fin N, P.eval (z j) = 0 := by
    intro j
    rw [hP, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hdiagA : V * companion N P * L = Matrix.diagonal z := by
    rw [vandermonde_mul_companion P z hM hd hroot, mul_assoc, hVL, mul_one]
  set K : Matrix (Fin N × Fin N) (Fin N × Fin N) F :=
    companion N P ⊗ₖ (1 : Matrix (Fin N) (Fin N) F) -
      (1 : Matrix (Fin N) (Fin N) F) ⊗ₖ companion N P
  have hWK : (V ⊗ₖ V) * K * (L ⊗ₖ L) = Matrix.diagonal (fun p : Fin N × Fin N => z p.1 - z p.2) := by
    simp only [K, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_kronecker_mul, hdiagA, hVL, mul_one]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
      simp [Matrix.kroneckerMap_apply, h1, h2]
  have hWsq : (V ⊗ₖ V) * kronSq N P * (L ⊗ₖ L) =
      Matrix.diagonal (fun p : Fin N × Fin N => (z p.1 - z p.2) ^ 2) := by
    have hWL : (L ⊗ₖ L) * (V ⊗ₖ V) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hLV, Matrix.one_kronecker_one]
    have : (V ⊗ₖ V) * K ^ 2 * (L ⊗ₖ L) = ((V ⊗ₖ V) * K * (L ⊗ₖ L)) ^ 2 := by
      rw [sq, sq]
      calc
        (V ⊗ₖ V) * (K * K) * (L ⊗ₖ L)
          = (V ⊗ₖ V) * K * 1 * K * (L ⊗ₖ L) := by simp [Matrix.mul_assoc]
        _ = (V ⊗ₖ V) * K * ((L ⊗ₖ L) * (V ⊗ₖ V)) * K * (L ⊗ₖ L) := by rw [hWL]
        _ = (V ⊗ₖ V) * K * (L ⊗ₖ L) * ((V ⊗ₖ V) * K * (L ⊗ₖ L)) := by simp [Matrix.mul_assoc]
    change (V ⊗ₖ V) * K ^ 2 * (L ⊗ₖ L) = _
    rw [this, hWK, sq, Matrix.diagonal_mul_diagonal]
    simp [sq]
  have halt : ext2 V * discMatrix N P * ext2 L =
      Matrix.diagonal (fun p : Pairs N => (z p.1.1 - z p.1.2) ^ 2) := by
    have h := alt_conj V L (kronSq N P) (kronSq_swap N P)
    rw [hWsq] at h
    change ext2 V * alt (kronSq N P) * ext2 L = _
    rw [← h]
    ext p q
    simp only [alt, Matrix.diagonal_apply]
    have hnswap : p.1.swap ≠ q.1 := fun he => by
      have hp := p.2; have hq := q.2
      rw [← he] at hq
      exact lt_asymm hp hq
    simp only [hnswap, ↓reduceIte, sub_zero]
    by_cases hpq : p = q
    · subst hpq; simp
    · have : p.1 ≠ q.1 := fun he => hpq (Subtype.ext he)
      simp [hpq, this]
  have hLV2 : ext2 L * ext2 V = 1 := by rw [← ext2_mul, hLV, ext2_one]
  have hconj : (discMatrix N P).charpoly =
      (ext2 V * discMatrix N P * ext2 L).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hLV2, one_mul]
  rw [hconj, halt, Matrix.charpoly_diagonal]

private lemma card_pairs (N : ℕ) : Fintype.card (Pairs N) = N * (N - 1) / 2 := by
  have h2 : 2 * Fintype.card (Pairs N) = N * (N - 1) := by
    have hsum := sum_pairs_add_swap
      (fun p : Fin N × Fin N => if p.1 ≠ p.2 then (1 : ℕ) else 0)
      (fun i => by simp)
    simp only [Prod.fst_swap, Prod.snd_swap] at hsum
    have hlhs :
        (∑ p : Pairs N, ((if p.1.1 ≠ p.1.2 then (1 : ℕ) else 0) +
          (if p.1.2 ≠ p.1.1 then 1 else 0))) = 2 * Fintype.card (Pairs N) := by
      have : ∀ p : Pairs N, (if p.1.1 ≠ p.1.2 then (1 : ℕ) else 0) +
          (if p.1.2 ≠ p.1.1 then 1 else 0) = 2 := fun p => by
        simp [ne_of_lt p.2, ne_of_gt p.2]
      simp_rw [this]
      simp [mul_comm]
    have hrhs :
        (∑ i : Fin N × Fin N, if i.1 ≠ i.2 then (1 : ℕ) else 0) = N * (N - 1) := by
      rw [Fintype.sum_prod_type]
      have : ∀ a : Fin N, (∑ b : Fin N, if a ≠ b then (1 : ℕ) else 0) = N - 1 := fun a => by
        rw [Finset.sum_boole, Nat.cast_id]
        have heq : Finset.univ.filter (fun b : Fin N => a ≠ b) = Finset.univ.erase a := by
          ext b; simp [ne_comm]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      simp_rw [this]
      simp
    rw [hlhs, hrhs] at hsum
    exact hsum
  omega

private lemma eval_derivative_prod_roots {S : Type*} [CommRing S] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → S) {i : ι} (hi : i ∈ s) :
    eval (z i) (∏ j ∈ s, (X - C (z j))).derivative = ∏ j ∈ s.erase i, (z i - z j) := by
  induction s using Finset.induction with
  | empty => simp at hi
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, derivative_mul, eval_add, eval_mul, eval_mul,
      derivative_X_sub_C, eval_one, one_mul, eval_sub, eval_X, eval_C]
    by_cases hia : i = a
    · subst hia
      simp [Finset.erase_insert hat, eval_prod]
    · have hit : i ∈ t := by simpa [hia] using hi
      rw [ih hit, Finset.erase_insert_of_ne (Ne.symm hia), Finset.prod_insert (by simp [hat]),
        eval_prod, Finset.prod_eq_zero hit (by simp), zero_add]

private lemma discr_map_eq_prod_sq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (N : ℕ) (P : R[X]) (z : Fin N → S) (hM : P.Monic) (hd : P.natDegree = N)
    (hP : P.map (algebraMap R S) = ∏ i : Fin N, (X - C (z i))) :
    algebraMap R S P.discr = ∏ p : Pairs N, (z p.1.1 - z p.1.2) ^ 2 := by
  nontriviality S
  by_cases hN : N = 0
  · subst hN
    have hP1 : P = C 1 := by simpa using hM.natDegree_eq_zero.mp hd
    subst hP1
    have : IsEmpty (Pairs 0) := ⟨fun p => Fin.elim0 p.1.1⟩
    rw [discr_C, map_one, Finset.univ_eq_empty, Finset.prod_empty]
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  set f := algebraMap R S
  have hPmap_deg : (P.map f).natDegree = N := by rw [hM.natDegree_map, hd]
  have hres_map :
      (P.map f).resultant (P.map f).derivative N (N - 1) =
        f (P.resultant P.derivative N (N - 1)) := by
    rw [derivative_map, resultant_map_map]
  have hres_discr :
      (P.map f).resultant (P.map f).derivative N (N - 1) =
        (-1) ^ (N * (N - 1) / 2) * f P.discr := by
    rw [hres_map, ← hd, resultant_deriv (by
      rw [← natDegree_pos_iff_degree_pos, hd]; exact hNpos)]
    simp only [hM.leadingCoeff, mul_one, map_mul, map_pow, map_neg, map_one]
  have hderiv_deg : (P.map f).derivative.natDegree ≤ N - 1 := by
    have := natDegree_derivative_le (P.map f)
    omega
  have hres_prod :
      (P.map f).resultant (P.map f).derivative N (N - 1) =
        ∏ i : Fin N, eval (z i) (P.map f).derivative := by
    have hlc_prod : ∏ i : Fin N, (X - C (z i)).leadingCoeff ≠ 0 := by
      simp [leadingCoeff_X_sub_C]
    have hdeg_prod : (∏ i : Fin N, (X - C (z i))).natDegree = N := by
      rw [natDegree_prod' _ _ hlc_prod]
      simp
    calc
      (P.map f).resultant (P.map f).derivative N (N - 1)
        = (∏ i : Fin N, (X - C (z i))).resultant (P.map f).derivative
            (∏ i : Fin N, (X - C (z i))).natDegree (N - 1) := by
              rw [hdeg_prod]; congr 1
      _ = ∏ i : Fin N, (X - C (z i)).resultant (P.map f).derivative
            (X - C (z i)).natDegree (N - 1) :=
              resultant_prod_left Finset.univ (fun i : Fin N => X - C (z i))
                (P.map f).derivative (N - 1) hlc_prod hderiv_deg
      _ = ∏ i : Fin N, eval (z i) (P.map f).derivative :=
              Finset.prod_congr rfl fun i _ => by
                rw [natDegree_X_sub_C]
                have hres1 := resultant_X_sub_C_pow_left (z i) (P.map f).derivative 1 (N - 1) hderiv_deg
                rwa [pow_one, pow_one] at hres1
  have heval_deriv : ∀ i : Fin N,
      eval (z i) (P.map f).derivative = ∏ j ∈ Finset.univ.erase i, (z i - z j) := fun i => by
    rw [hP]
    exact eval_derivative_prod_roots Finset.univ z (Finset.mem_univ i)
  have hprod_eq :
      (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, (z i - z j)) =
        (-1) ^ (N * (N - 1) / 2) * ∏ p : Pairs N, (z p.1.1 - z p.1.2) ^ 2 := by
    have h1 :
        (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, (z i - z j)) =
          ∏ q : Fin N × Fin N, if q.1 = q.2 then 1 else z q.1 - z q.2 := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      have : (∏ j : Fin N, if i = j then 1 else z i - z j) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin N => i ≠ j), (z i - z j) := by
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
      rw [this]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext j; simp [ne_comm]
    rw [h1]
    have h2 :
        (∏ q : Fin N × Fin N, if q.1 = q.2 then 1 else z q.1 - z q.2) =
          ∏ p : Pairs N, ((if p.1.1 = p.1.2 then 1 else z p.1.1 - z p.1.2) *
            (if p.1.2 = p.1.1 then 1 else z p.1.2 - z p.1.1)) :=
      (prod_pairs_mul_swap (fun q : Fin N × Fin N => if q.1 = q.2 then 1 else z q.1 - z q.2)
        (fun i => by simp)).symm
    rw [h2]
    have h3 : ∀ p : Pairs N,
        (if p.1.1 = p.1.2 then (1 : S) else z p.1.1 - z p.1.2) *
          (if p.1.2 = p.1.1 then 1 else z p.1.2 - z p.1.1) =
        (-1) * (z p.1.1 - z p.1.2) ^ 2 := fun p => by
      simp [ne_of_lt p.2, ne_of_gt p.2]; ring
    simp_rw [h3]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_pairs]
  have htot : (-1 : S) ^ (N * (N - 1) / 2) * f P.discr =
      (-1 : S) ^ (N * (N - 1) / 2) * ∏ p : Pairs N, (z p.1.1 - z p.1.2) ^ 2 := by
    rw [← hres_discr, hres_prod]
    simp_rw [heval_deriv]
    exact hprod_eq
  have hcancel := congrArg (fun x => (-1 : S) ^ (N * (N - 1) / 2) * x) htot
  simp only [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hcancel
  exact hcancel

private theorem main_proof :
    ∀ (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (N : ℕ) (P : R[X])
      (z : Fin N → S), P.Monic → P.natDegree = N →
      P.map (algebraMap R S) = ∏ i, (X - C (z i)) →
      (discMatrix N P).charpoly.map (algebraMap R S) =
          ∏ p : Pairs N, (X - C ((z p.1.1 - z p.1.2) ^ 2)) ∧
        algebraMap R S ((discMatrix N P).charpoly.coeff 0) =
          (-1) ^ (N * (N - 1) / 2) * algebraMap R S P.discr := by
  intro R S _ _ _ N P z hM hd hP
  have hpart1 : (discMatrix N P).charpoly.map (algebraMap R S) =
      ∏ p : Pairs N, (X - C ((z p.1.1 - z p.1.2) ^ 2)) := by
    rw [← Matrix.charpoly_map, discMatrix_map]
    let U := MvPolynomial (Fin N) ℤ
    let Z : Fin N → U := MvPolynomial.X
    let PU : U[X] := ∏ i : Fin N, (X - C (Z i))
    have hPU_monic : PU.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (Z i)
    have hPU_deg : PU.natDegree = N := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (Z i)]
      simp
    let F := FractionRing U
    let ι : U →+* F := algebraMap U F
    have hι_inj : Function.Injective ι := IsFractionRing.injective U F
    let ZF : Fin N → F := ι ∘ Z
    have hZF_inj : Function.Injective ZF := by
      intro i j hij
      have hZij : MvPolynomial.X i = (MvPolynomial.X j : U) := hι_inj hij
      by_contra hne
      have hne' : j ≠ i := Ne.symm hne
      have := congrArg (MvPolynomial.eval (fun k : Fin N => if k = i then (1 : ℤ) else 0)) hZij
      simp [hne'] at this
    have hPF : PU.map ι = ∏ i : Fin N, (X - C (ZF i)) := by
      simp [PU, ZF, Polynomial.map_prod, Polynomial.map_sub]
    have hchar_F : (discMatrix N (PU.map ι)).charpoly =
        ∏ p : Pairs N, (X - C ((ZF p.1.1 - ZF p.1.2) ^ 2)) :=
      charpoly_discMatrix_of_injective (PU.map ι) ZF (hPU_monic.map ι)
        (by rw [hPU_monic.natDegree_map, hPU_deg]) hPF hZF_inj
    have hchar_U : (discMatrix N PU).charpoly =
        ∏ p : Pairs N, (X - C ((Z p.1.1 - Z p.1.2) ^ 2)) := by
      apply Polynomial.map_injective ι hι_inj
      rw [← Matrix.charpoly_map, discMatrix_map, hchar_F]
      simp [ZF, Polynomial.map_prod, Polynomial.map_sub, map_pow]
    let ev : U →+* S := MvPolynomial.eval₂Hom (Int.castRingHom S) z
    have hevX : ∀ i : Fin N, ev (Z i) = z i := fun i => MvPolynomial.eval₂Hom_X' _ _ i
    have hev_PU : PU.map ev = P.map (algebraMap R S) := by
      rw [hP]
      simp [PU, Polynomial.map_prod, Polynomial.map_sub, hevX]
    calc
      (discMatrix N (P.map (algebraMap R S))).charpoly
        = (discMatrix N (PU.map ev)).charpoly := by rw [hev_PU]
      _ = (discMatrix N PU).charpoly.map ev := by rw [← discMatrix_map, Matrix.charpoly_map]
      _ = (∏ p : Pairs N, (X - C ((Z p.1.1 - Z p.1.2) ^ 2))).map ev := by rw [hchar_U]
      _ = ∏ p : Pairs N, (X - C ((z p.1.1 - z p.1.2) ^ 2)) := by
            simp [Polynomial.map_prod, Polynomial.map_sub, map_pow, hevX]
  refine ⟨hpart1, ?_⟩
  have hev0 := congrArg (eval 0) hpart1
  rw [← coeff_zero_eq_eval_zero, coeff_map, eval_prod] at hev0
  rw [hev0]
  have : (∏ p : Pairs N, eval 0 (X - C ((z p.1.1 - z p.1.2) ^ 2))) =
      ∏ p : Pairs N, ((-1 : S) * (z p.1.1 - z p.1.2) ^ 2) :=
    Finset.prod_congr rfl fun p _ => by simp
  rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_pairs,
    discr_map_eq_prod_sq N P z hM hd hP]

end OMA.P_mo_172071_c2

theorem OMA.solution : type_of% @OMA.S_mo_172071_c2.main :=
  OMA.P_mo_172071_c2.main_proof
