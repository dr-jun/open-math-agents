import OMAStatements.S_mo_280031_c2

namespace OMA.P_mo_280031_c2

open OMA.S_mo_280031_c2 MeasureTheory Module
open scoped Matrix

private def bilin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, (A i j + A j i) * x i * y j

private def qR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j : ℝ) * x i * x j

private def bR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ((A i j : ℝ) + (A j i : ℝ)) * x i * y j

private lemma quad_comb {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) (a b : ℤ) :
    quad A (fun i => a * x i - b * y i) =
      a ^ 2 * quad A x - a * b * bilin A x y + b ^ 2 * quad A y := by
  simp only [quad, bilin, Int.cast_id, Finset.mul_sum]
  rw [show (∑ i, ∑ j, A i j * (a * x i - b * y i) * (a * x j - b * y j)) =
      (∑ i, ∑ j, a ^ 2 * (A i j * x i * x j)) -
      (∑ i, ∑ j, a * b * (A i j * x i * y j)) -
      (∑ i, ∑ j, a * b * (A i j * y i * x j)) +
      (∑ i, ∑ j, b ^ 2 * (A i j * y i * y j)) by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring]
  have hswap : (∑ i, ∑ j, a * b * (A i j * y i * x j)) =
      ∑ i, ∑ j, a * b * (A j i * x i * y j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hswap]
  have hmid : (∑ i, ∑ j, a * b * (A i j * x i * y j)) +
      (∑ i, ∑ j, a * b * (A j i * x i * y j)) =
      ∑ i, ∑ j, a * b * ((A i j + A j i) * x i * y j) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

private lemma quad_reflect {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ)
    (hx : quad A x = 0) :
    quad A (fun i => quad A y * x i - bilin A x y * y i) = 0 := by
  rw [quad_comb, hx]; ring

private lemma quad_cast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    ((quad A x : ℤ) : ℝ) = qR A (fun i => (x i : ℝ)) := by
  simp [quad, qR]

private lemma bilin_cast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) :
    (bilin A x y : ℝ) = bR A (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) := by
  simp [bilin, bR]

private lemma qR_add_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x e : Fin n → ℝ) (c : ℝ) :
    qR A (fun i => c * x i + e i) = c ^ 2 * qR A x + c * bR A x e + qR A e := by
  simp only [qR, bR, Finset.mul_sum]
  rw [show (∑ i, ∑ j, (A i j : ℝ) * (c * x i + e i) * (c * x j + e j)) =
      (∑ i, ∑ j, c ^ 2 * ((A i j : ℝ) * x i * x j)) +
      (∑ i, ∑ j, c * ((A i j : ℝ) * x i * e j)) +
      (∑ i, ∑ j, c * ((A i j : ℝ) * e i * x j)) +
      (∑ i, ∑ j, (A i j : ℝ) * e i * e j) by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring]
  have hswap : (∑ i, ∑ j, c * ((A i j : ℝ) * e i * x j)) =
      ∑ i, ∑ j, c * ((A j i : ℝ) * x i * e j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hswap]
  have hmid : (∑ i, ∑ j, c * ((A i j : ℝ) * x i * e j)) +
      (∑ i, ∑ j, c * ((A j i : ℝ) * x i * e j)) =
      ∑ i, ∑ j, c * (((A i j : ℝ) + (A j i : ℝ)) * x i * e j) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

private lemma bR_add_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x e : Fin n → ℝ) (c : ℝ) :
    bR A x (fun i => c * x i + e i) = 2 * c * qR A x + bR A x e := by
  simp only [bR, qR, Finset.mul_sum]
  rw [show (∑ i, ∑ j, ((A i j : ℝ) + (A j i : ℝ)) * x i * (c * x j + e j)) =
      (∑ i, ∑ j, c * ((A i j : ℝ) * x i * x j)) +
      (∑ i, ∑ j, c * ((A j i : ℝ) * x i * x j)) +
      (∑ i, ∑ j, ((A i j : ℝ) + (A j i : ℝ)) * x i * e j) by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring]
  have hswap : (∑ i, ∑ j, c * ((A j i : ℝ) * x i * x j)) =
      ∑ i, ∑ j, c * ((A i j : ℝ) * x i * x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hswap]
  have h2 : (∑ i, ∑ j, 2 * c * ((A i j : ℝ) * x i * x j)) =
      (∑ i, ∑ j, c * ((A i j : ℝ) * x i * x j)) +
      (∑ i, ∑ j, c * ((A i j : ℝ) * x i * x j)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

private lemma abs_qR_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (e : Fin n → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (he : ∀ i, |e i| ≤ δ) :
    |qR A e| ≤ (∑ i, ∑ j, |(A i j : ℝ)|) * δ ^ 2 := by
  calc |qR A e|
      ≤ ∑ i, |∑ j, (A i j : ℝ) * e i * e j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |(A i j : ℝ) * e i * e j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |(A i j : ℝ)| * δ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simp only [abs_mul, sq]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (he i) (he j) (abs_nonneg _) hδ) (abs_nonneg _)
    _ = (∑ i, ∑ j, |(A i j : ℝ)|) * δ ^ 2 := by
        simp only [Finset.sum_mul]

private lemma abs_bR_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x e : Fin n → ℝ)
    {X δ : ℝ} (hX : 0 ≤ X) (hx : ∀ i, |x i| ≤ X) (he : ∀ i, |e i| ≤ δ) :
    |bR A x e| ≤ 2 * (∑ i, ∑ j, |(A i j : ℝ)|) * X * δ := by
  have h1 : |bR A x e| ≤ ∑ i, ∑ j, (|(A i j : ℝ)| + |(A j i : ℝ)|) * (X * δ) := by
    calc |bR A x e|
        ≤ ∑ i, |∑ j, ((A i j : ℝ) + (A j i : ℝ)) * x i * e j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |((A i j : ℝ) + (A j i : ℝ)) * x i * e j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, (|(A i j : ℝ)| + |(A j i : ℝ)|) * (X * δ) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul, mul_assoc]
          refine mul_le_mul (abs_add_le _ _) ?_ (by positivity) (by positivity)
          exact mul_le_mul (hx i) (he j) (abs_nonneg _) hX
  have hsum : (∑ i, ∑ j, (|(A i j : ℝ)| + |(A j i : ℝ)|) * (X * δ)) =
      2 * (∑ i, ∑ j, |(A i j : ℝ)|) * X * δ := by
    have hsw : (∑ i, ∑ j, |(A j i : ℝ)|) = ∑ i, ∑ j, |(A i j : ℝ)| := Finset.sum_comm
    simp only [← Finset.sum_mul, Finset.sum_add_distrib, hsw]
    ring
  linarith

private lemma exists_minkowski_approx {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℤ) {X : ℕ} (hX : 1 ≤ X)
    (k : Fin n) (hxk : x k = X) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hvol : 1 < t * δ ^ (n - 1)) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ |(v k : ℝ)| ≤ t ∧
      ∀ i, |(v i : ℝ) - (v k : ℝ) * ((x i : ℝ) / (X : ℝ))| ≤ δ := by
  let M : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if i = j then (if i = k then t⁻¹ else δ⁻¹)
    else if j = k then -((x i : ℝ) / (X : ℝ)) * δ⁻¹ else 0
  have hdet : M.det = t⁻¹ * (δ⁻¹) ^ (n - 1) := by
    let z0 : Fin n := ⟨0, by omega⟩
    let e : Fin n ≃ Fin n := Equiv.swap z0 k
    let M' : Matrix (Fin n) (Fin n) ℝ := M.submatrix e e
    have heq : M'.det = M.det := Matrix.det_reindex_self e M
    have hlow : M'.IsLowerTriangular := by
      intro i j hij
      change (M (e i) (e j)) = 0
      have hne : e i ≠ e j := e.injective.ne (ne_of_lt hij)
      have hjk : e j ≠ k := by
        intro h
        have hj0 : j = z0 := e.injective (by simp [e, h])
        have hlt : i.val < j.val := hij
        simp [hj0, z0] at hlt
      simp [M, hne, hjk]
    rw [← heq, Matrix.det_of_isLowerTriangular M' hlow]
    have hprod : (∏ i : Fin n, M' i i) = ∏ i : Fin n, (if i = k then t⁻¹ else δ⁻¹) := by
      refine Fintype.prod_equiv e (fun i => M' i i) (fun i => if i = k then t⁻¹ else δ⁻¹) fun i => ?_
      change M (e i) (e i) = _
      simp [M]
    rw [hprod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = k then t⁻¹ else δ⁻¹) (Finset.mem_univ k)]
    simp only [if_true]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => δ⁻¹) fun i hi =>
      if_neg (Finset.ne_of_mem_erase hi)]
    simp
  have hdet_pos : 0 < M.det := by
    rw [hdet]; positivity
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  let f : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofBijective (Matrix.toLin' M)
      ⟨fun u v huv => by
          have := congrArg M⁻¹.mulVec huv
          simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit] using this,
        fun y => ⟨M⁻¹.mulVec y, by
          simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit]⟩⟩
  let b : Basis (Fin n) ℝ (Fin n → ℝ) := (Pi.basisFun ℝ (Fin n)).map f
  let L : AddSubgroup (Fin n → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have fund : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain' b volume
  let s : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have hvol_F : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal (t⁻¹ * (δ⁻¹) ^ (n - 1)) := by
    rw [ZSpan.volume_fundamentalDomain b]
    have hMat : Matrix.of b = Mᵀ := by
      ext i j
      rw [Matrix.of_apply, Matrix.transpose_apply, Basis.map_apply, Pi.basisFun_apply]
      change M.mulVec (Pi.single i 1) j = M j i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hMat, Matrix.det_transpose, hdet, abs_of_pos (by positivity)]
  have hvol_s : volume s = (2 : ENNReal) ^ n := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two, ENNReal.ofReal_ofNat,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlt : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (Fin n → ℝ) < volume s := by
    rw [hvol_F, hvol_s, Module.finrank_fin_fun]
    have hinv : t⁻¹ * (δ⁻¹) ^ (n - 1) < 1 := by
      rw [inv_pow, ← mul_inv]
      exact inv_lt_one_of_one_lt₀ hvol
    have h1 : ENNReal.ofReal (t⁻¹ * (δ⁻¹) ^ (n - 1)) < 1 := by
      simpa using ENNReal.ofReal_lt_one.mpr hinv
    have h2 : (2 : ENNReal) ^ n * ENNReal.ofReal (t⁻¹ * (δ⁻¹) ^ (n - 1)) < (2 : ENNReal) ^ n * 1 :=
      (ENNReal.mul_lt_mul_iff_right (pow_ne_zero n (by norm_num)) (by finiteness)).mpr h1
    simpa [mul_comm] using h2
  have hsymm : ∀ w ∈ s, -w ∈ s := by
    intro w hw i _
    have hi := hw i (Set.mem_univ i)
    simp only [Pi.neg_apply, Set.mem_Icc] at hi ⊢
    constructor <;> linarith
  have hconv : Convex ℝ s := convex_pi fun _ _ => convex_Icc (-1 : ℝ) 1
  have hmem_int : ∀ w : L, ∀ i : Fin n, ∃ z : ℤ, (z : ℝ) = b.repr w.1 i := by
    intro w i
    have hwL' : w.1 ∈ Submodule.span ℤ (Set.range b) := w.2
    rw [Basis.mem_span_iff_repr_mem] at hwL'
    exact hwL' i
  have : Countable L := by
    let φ : L → (Fin n → ℤ) := fun w i => Classical.choose (hmem_int w i)
    have hφ : Function.Injective φ := by
      intro w1 w2 h
      apply Subtype.ext
      apply b.repr.injective
      ext i
      have h1 := Classical.choose_spec (hmem_int w1 i)
      have h2 := Classical.choose_spec (hmem_int w2 i)
      have hi : φ w1 i = φ w2 i := congrFun h i
      rw [← h1, ← h2]
      exact congrArg (Int.cast : ℤ → ℝ) hi
    exact hφ.countable
  obtain ⟨⟨w, hwL⟩, hw_ne, hws⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hsymm hconv hlt
  change w ∈ s at hws
  have hv_ex : ∃ v : Fin n → ℤ, (∀ i, b.repr w i = (v i : ℝ)) := by
    choose v hv using hmem_int ⟨w, hwL⟩
    exact ⟨v, fun i => (hv i).symm⟩
  obtain ⟨v, hv⟩ := hv_ex
  have hw_eq : w = M.mulVec (fun i => (v i : ℝ)) := by
    have hsum := b.sum_repr w
    rw [← hsum]
    have : ∑ i, b.repr w i • b i = f (∑ i, (v i : ℝ) • Pi.basisFun ℝ (Fin n) i) := by
      simp only [map_sum, map_smul, b, Basis.map_apply, hv]
    rw [this]
    have hvsum : ∑ i, (v i : ℝ) • Pi.basisFun ℝ (Fin n) i = fun i => (v i : ℝ) := by
      ext j; simp [Pi.basisFun_apply, Pi.single_apply]
    rw [hvsum]
    rfl
  refine ⟨v, ?_, ?_, ?_⟩
  · intro hv0
    apply hw_ne
    apply Subtype.ext
    change w = 0
    rw [hw_eq, hv0]
    simp only [Pi.zero_apply, Int.cast_zero]
    exact Matrix.mulVec_zero M
  · have hk := hws k (Set.mem_univ k)
    rw [hw_eq] at hk
    have hmk : M.mulVec (fun i => (v i : ℝ)) k = t⁻¹ * (v k : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, M]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Ne.symm hjk, hjk]
      · intro h; exact (h (Finset.mem_univ k)).elim
    rw [hmk, Set.mem_Icc] at hk
    rw [abs_le]
    have : -1 ≤ t⁻¹ * (v k : ℝ) ∧ t⁻¹ * (v k : ℝ) ≤ 1 := hk
    constructor <;> nlinarith [inv_mul_cancel₀ ht.ne']
  · intro i
    by_cases hik : i = k
    · subst hik
      have hXne : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hxk, Int.cast_natCast, div_self hXne, mul_one, sub_self, abs_zero]
      exact hδ.le
    · have hi := hws i (Set.mem_univ i)
      rw [hw_eq] at hi
      have hmi : M.mulVec (fun j => (v j : ℝ)) i =
          δ⁻¹ * ((v i : ℝ) - (v k : ℝ) * ((x i : ℝ) / (X : ℝ))) := by
        simp only [Matrix.mulVec, dotProduct, M]
        have hsum : (∑ j : Fin n,
            (if i = j then (if i = k then t⁻¹ else δ⁻¹)
              else if j = k then -((x i : ℝ) / (X : ℝ)) * δ⁻¹ else 0) * (v j : ℝ)) =
            (∑ j ∈ ({i, k} : Finset (Fin n)),
            (if i = j then (if i = k then t⁻¹ else δ⁻¹)
              else if j = k then -((x i : ℝ) / (X : ℝ)) * δ⁻¹ else 0) * (v j : ℝ)) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [Ne.symm hj.1, hj.2]
        rw [hsum, Finset.sum_pair hik]
        simp [hik]
        ring
      rw [hmi, Set.mem_Icc] at hi
      rw [abs_le]
      constructor <;> nlinarith [inv_mul_cancel₀ hδ.ne']

private lemma hasBoundedZero_of_hasZero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hdet : A.det ≠ 0) (hz : HasZero A ℤ) : HasBoundedZero A := by
  classical
  have hn : 2 ≤ n := by
    by_contra hlt
    have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl
    · obtain ⟨x, hx, _⟩ := hz
      exact hx (Subsingleton.elim x 0)
    · obtain ⟨x, hx, hq⟩ := hz
      have hA : A 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using hdet
      have hq' : A 0 0 * x 0 * x 0 = 0 := by simpa [quad] using hq
      have hx0 : x 0 = 0 := by
        rcases mul_eq_zero.mp hq' with h1 | h2
        · rcases mul_eq_zero.mp h1 with hA0 | hx0
          · exact (hA hA0).elim
          · exact hx0
        · exact h2
      exact hx (funext fun i => by fin_cases i; exact hx0)
  have hF_pos : 1 ≤ ∑ k, ∑ l, |A k l| := by
    have hA_ne : ∃ k l, A k l ≠ 0 := by
      by_contra hall
      push Not at hall
      have hA0 : A = 0 := Matrix.ext hall
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      rw [hA0, Matrix.det_zero] at hdet
      exact hdet rfl
    obtain ⟨k, l, hkl⟩ := hA_ne
    have h1 : 1 ≤ |A k l| := Int.one_le_abs hkl
    have h2 : |A k l| ≤ ∑ l', |A k l'| :=
      Finset.single_le_sum (f := fun l' => |A k l'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    have h3 : ∑ l', |A k l'| ≤ ∑ k', ∑ l', |A k' l'| :=
      Finset.single_le_sum (f := fun k' => ∑ l', |A k' l'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    linarith
  let P : ℕ → Prop := fun X => ∃ x : Fin n → ℤ, x ≠ 0 ∧ quad A x = 0 ∧ ∀ i, |x i| ≤ (X : ℤ)
  have hP : ∃ X, P X := by
    obtain ⟨x, hx, hq⟩ := hz
    refine ⟨Finset.univ.sup fun i => (x i).natAbs, x, hx, hq, fun i => ?_⟩
    have := Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)
    have habs : |x i| = ((x i).natAbs : ℤ) := Int.abs_eq_natAbs (x i)
    rw [habs]
    exact Int.ofNat_le.mpr this
  let X : ℕ := Nat.find hP
  obtain ⟨x0, hx0_ne, hx0_q, hx0_bd⟩ := Nat.find_spec hP
  have hX_pos : 1 ≤ X := by
    by_contra h0
    have hX0 : X = 0 := by omega
    apply hx0_ne
    funext i
    have := hx0_bd i
    change |x0 i| ≤ (X : ℤ) at this
    rw [hX0] at this
    simpa using this
  have hX_att : ∃ k : Fin n, |x0 k| = (X : ℤ) := by
    by_contra hno
    push Not at hno
    have hlt : P (X - 1) := by
      refine ⟨x0, hx0_ne, hx0_q, fun i => ?_⟩
      have h1 := hx0_bd i
      have h2 := hno i
      have h3 : |x0 i| < (X : ℤ) := lt_of_le_of_ne h1 h2
      omega
    exact Nat.find_min hP (by omega : X - 1 < X) hlt
  obtain ⟨k, hk_abs⟩ := hX_att
  let x : Fin n → ℤ := if x0 k = (X : ℤ) then x0 else -x0
  have hx_ne : x ≠ 0 := by
    dsimp [x]; split_ifs <;> simp [hx0_ne]
  have hx_q : quad A x = 0 := by
    dsimp [x]; split_ifs
    · exact hx0_q
    · simp only [quad, Pi.neg_apply, mul_neg, neg_mul, neg_neg]
      exact hx0_q
  have hx_bd : ∀ i, |x i| ≤ (X : ℤ) := by
    intro i; dsimp [x]; split_ifs
    · exact hx0_bd i
    · simp; exact hx0_bd i
  have hxk : x k = (X : ℤ) := by
    dsimp [x]; split_ifs with h
    · exact h
    · simp only [Pi.neg_apply]
      rcases abs_eq (by positivity : (0 : ℤ) ≤ X) |>.mp hk_abs with h1 | h2
      · exact (h h1).elim
      · linarith
  have hX_bound : (X : ℤ) ^ 2 ≤ (3 * ∑ k', ∑ l', |A k' l'|) ^ (n - 1) := by
    by_contra hbig
    push Not at hbig
    set F : ℝ := ∑ k', ∑ l', |(A k' l' : ℝ)|
    have hF_eq : ((∑ k', ∑ l', |A k' l'| : ℤ) : ℝ) = F := by
      simp [F]
    have hF_ge1 : (1 : ℝ) ≤ F := by
      rw [← hF_eq]; exact_mod_cast hF_pos
    have hbigR : (3 * F) ^ (n - 1) < (X : ℝ) ^ 2 := by
      have : ((3 * ∑ k', ∑ l', |A k' l'| : ℤ) : ℝ) ^ (n - 1) < ((X : ℤ) : ℝ) ^ 2 := by
        exact_mod_cast hbig
      simpa [hF_eq] using this
    have hXr_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_pos
    have h3F_pos : (0 : ℝ) < 3 * F := by linarith
    let s1 : ℝ := ((X : ℝ)⁻¹) ^ ((1 : ℝ) / ((n - 1 : ℕ) : ℝ))
    let s2 : ℝ := (Real.sqrt (3 * F))⁻¹
    have hs1_pos : 0 < s1 := Real.rpow_pos_of_pos (inv_pos.mpr hXr_pos) _
    have hs2_pos : 0 < s2 := inv_pos.mpr (Real.sqrt_pos.mpr h3F_pos)
    have hnm1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs1_pow : s1 ^ (n - 1) = (X : ℝ)⁻¹ := by
      dsimp [s1]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hXr_pos.le)]
      rw [one_div_mul_cancel hnm1_ne, Real.rpow_one]
    have hs2_sq : s2 ^ 2 = (3 * F)⁻¹ := by
      dsimp [s2]
      rw [inv_pow, Real.sq_sqrt h3F_pos.le]
    have hs1_lt_s2 : s1 < s2 := by
      refine lt_of_pow_lt_pow_left₀ (2 * (n - 1)) hs2_pos.le ?_
      rw [show s1 ^ (2 * (n - 1)) = (s1 ^ (n - 1)) ^ 2 by ring,
          show s2 ^ (2 * (n - 1)) = (s2 ^ 2) ^ (n - 1) by ring,
          hs1_pow, hs2_sq, inv_pow, inv_pow]
      exact inv_strictAnti₀ (by positivity) hbigR
    obtain ⟨δ, hs1_δ, hδ_s2⟩ := exists_between hs1_lt_s2
    have hδ_pos : 0 < δ := lt_trans hs1_pos hs1_δ
    have hδ_vol : 1 < (X : ℝ) * δ ^ (n - 1) := by
      have hpow : (X : ℝ)⁻¹ < δ ^ (n - 1) := by
        rw [← hs1_pow]
        exact pow_lt_pow_left₀ hs1_δ hs1_pos.le (by omega)
      calc (1 : ℝ) = (X : ℝ) * (X : ℝ)⁻¹ := (mul_inv_cancel₀ hXr_pos.ne').symm
        _ < (X : ℝ) * δ ^ (n - 1) := mul_lt_mul_of_pos_left hpow hXr_pos
    have hδ_quad : 3 * F * δ ^ 2 < 1 := by
      have hsq : δ ^ 2 < (3 * F)⁻¹ := by
        rw [← hs2_sq]
        exact pow_lt_pow_left₀ hδ_s2 hδ_pos.le (by omega)
      calc 3 * F * δ ^ 2 < 3 * F * (3 * F)⁻¹ := mul_lt_mul_of_pos_left hsq h3F_pos
        _ = 1 := mul_inv_cancel₀ h3F_pos.ne'
    have hδ_lt1 : δ < 1 := by nlinarith
    have ht_lt : (δ ^ (n - 1))⁻¹ < (X : ℝ) := by
      rw [inv_lt_comm₀ (pow_pos hδ_pos _) hXr_pos]
      have : (X : ℝ)⁻¹ < δ ^ (n - 1) := by
        rw [← hs1_pow]; exact pow_lt_pow_left₀ hs1_δ hs1_pos.le (by omega)
      exact this
    obtain ⟨t, ht1, ht2⟩ := exists_between ht_lt
    have ht_pos : 0 < t := lt_trans (inv_pos.mpr (pow_pos hδ_pos _)) ht1
    have ht_vol : 1 < t * δ ^ (n - 1) := by
      calc (1 : ℝ) = (δ ^ (n - 1))⁻¹ * δ ^ (n - 1) := (inv_mul_cancel₀ (pow_pos hδ_pos _).ne').symm
        _ < t * δ ^ (n - 1) := mul_lt_mul_of_pos_right ht1 (pow_pos hδ_pos _)
    obtain ⟨v0, hv0_ne, hv0k, hv0_app⟩ :=
      exists_minkowski_approx hn x hX_pos k hxk ht_pos hδ_pos ht_vol
    let v : Fin n → ℤ := if 0 ≤ v0 k then v0 else -v0
    have hv_ne : v ≠ 0 := by dsimp [v]; split_ifs <;> simp [hv0_ne]
    have hvk_nn : 0 ≤ v k := by dsimp [v]; split_ifs with h <;> linarith [Pi.neg_apply v0 k]
    have hvk_le : (v k : ℝ) ≤ t := by
      dsimp [v]; split_ifs
      · exact (abs_le.mp hv0k).2
      · simp only [Pi.neg_apply, Int.cast_neg]; linarith [(abs_le.mp hv0k).1]
    have hv_app : ∀ i, |(v i : ℝ) - (v k : ℝ) * ((x i : ℝ) / (X : ℝ))| ≤ δ := by
      intro i; dsimp [v]; split_ifs
      · exact hv0_app i
      · simp only [Pi.neg_apply, Int.cast_neg]
        have := hv0_app i
        rwa [show -(v0 i : ℝ) - -(v0 k : ℝ) * ((x i : ℝ) / (X : ℝ)) =
            -((v0 i : ℝ) - (v0 k : ℝ) * ((x i : ℝ) / (X : ℝ))) by ring, abs_neg]
    have hvk_ltX : v k < (X : ℤ) := by
      have : (v k : ℝ) < (X : ℝ) := lt_of_le_of_lt hvk_le ht2
      exact_mod_cast this
    have hv_lt : ∀ i, |v i| ≤ (X - 1 : ℕ) := by
      intro i
      have h1 : |(v i : ℝ)| ≤ (v k : ℝ) * (|(x i : ℝ)| / (X : ℝ)) + δ := by
        have htri := abs_add_le ((v i : ℝ) - (v k : ℝ) * ((x i : ℝ) / (X : ℝ)))
          ((v k : ℝ) * ((x i : ℝ) / (X : ℝ)))
        simp only [sub_add_cancel] at htri
        have hvk_r_nn : (0 : ℝ) ≤ (v k : ℝ) := by exact_mod_cast hvk_nn
        rw [abs_mul, abs_div, abs_of_nonneg hvk_r_nn, abs_of_pos hXr_pos] at htri
        linarith [hv_app i]
      have h2 : |(x i : ℝ)| / (X : ℝ) ≤ 1 := by
        rw [div_le_one hXr_pos]; exact_mod_cast hx_bd i
      have h3 : (v k : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : v k ≤ (X - 1 : ℕ))
      have h4 : |(v i : ℝ)| < (X : ℝ) := by
        have hvk_r_nn : (0 : ℝ) ≤ (v k : ℝ) := by exact_mod_cast hvk_nn
        have : (v k : ℝ) * (|(x i : ℝ)| / (X : ℝ)) ≤ (v k : ℝ) :=
          mul_le_of_le_one_right hvk_r_nn h2
        have hX1 : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hX_pos
        linarith
      have h5 : |v i| < (X : ℤ) := by exact_mod_cast h4
      omega
    by_cases hqy : quad A v = 0
    · exact Nat.find_min hP (by omega : X - 1 < X) ⟨v, hv_ne, hqy, hv_lt⟩
    · let z : Fin n → ℤ := fun i => quad A v * x i - bilin A x v * v i
      have hz_q : quad A z = 0 := quad_reflect A x v hx_q
      have hz_ne : z ≠ 0 := by
        intro hz0
        have hmul : ∀ i, quad A v * x i = bilin A x v * v i := fun i =>
          sub_eq_zero.mp (congrFun hz0 i)
        have hb0 : bilin A x v = 0 := by
          have : quad A (fun i => bilin A x v * v i) = 0 := by
            have heq : (fun i => bilin A x v * v i) = (fun i => quad A v * x i) :=
              funext fun i => (hmul i).symm
            rw [heq]
            have hqsc : quad A (fun i => quad A v * x i) = quad A v ^ 2 * quad A x := by
              have := quad_comb A x 0 (quad A v) 0; simpa using this
            rw [hqsc, hx_q, mul_zero]
          have hqsc : quad A (fun i => bilin A x v * v i) = bilin A x v ^ 2 * quad A v := by
            have := quad_comb A v 0 (bilin A x v) 0; simpa using this
          rw [hqsc] at this
          rcases mul_eq_zero.mp this with h1 | h2
          · exact (pow_eq_zero_iff (by norm_num)).mp h1
          · exact (hqy h2).elim
        apply hx_ne
        funext i
        have := hmul i
        rw [hb0, zero_mul] at this
        exact (mul_eq_zero.mp this).resolve_left hqy
      let c : ℝ := (v k : ℝ) / (X : ℝ)
      let e : Fin n → ℝ := fun i => (v i : ℝ) - c * (x i : ℝ)
      have hv_decomp : (fun i => (v i : ℝ)) = fun i => c * (x i : ℝ) + e i := by
        funext i; dsimp [e]; ring
      have he_bd : ∀ i, |e i| ≤ δ := by
        intro i; dsimp [e, c]
        have := hv_app i
        rwa [show (v k : ℝ) * ((x i : ℝ) / (X : ℝ)) = (v k : ℝ) / (X : ℝ) * (x i : ℝ) by ring]
          at this
      have hx_bdR : ∀ i, |(x i : ℝ)| ≤ (X : ℝ) := fun i => by exact_mod_cast hx_bd i
      have hqxR : qR A (fun i => (x i : ℝ)) = 0 := by rw [← quad_cast, hx_q]; simp
      have hqv_eq : ((quad A v : ℤ) : ℝ) = c * bR A (fun i => (x i : ℝ)) e + qR A e := by
        rw [quad_cast, hv_decomp, qR_add_smul, hqxR]; ring
      have hbxv_eq : (bilin A x v : ℝ) = bR A (fun i => (x i : ℝ)) e := by
        rw [bilin_cast, hv_decomp, bR_add_smul, hqxR]; ring
      have hz_lt : ∀ i, |z i| ≤ (X - 1 : ℕ) := by
        intro i
        have hzi_eq : (z i : ℝ) = qR A e * (x i : ℝ) - bR A (fun j => (x j : ℝ)) e * e i := by
          dsimp [z]
          push_cast
          rw [hqv_eq, hbxv_eq]
          have : (v i : ℝ) = c * (x i : ℝ) + e i := by dsimp [e]; ring
          rw [this]; ring
        have hqe := abs_qR_le A e hδ_pos.le he_bd
        have hbe := abs_bR_le A (fun j => (x j : ℝ)) e hXr_pos.le hx_bdR he_bd
        have hbd1 : |(z i : ℝ)| ≤ |qR A e| * |(x i : ℝ)| +
            |bR A (fun j => (x j : ℝ)) e| * |e i| := by
          rw [hzi_eq]
          calc |qR A e * (x i : ℝ) - bR A (fun j => (x j : ℝ)) e * e i|
              ≤ |qR A e * (x i : ℝ)| + |bR A (fun j => (x j : ℝ)) e * e i| := abs_sub _ _
            _ = |qR A e| * |(x i : ℝ)| + |bR A (fun j => (x j : ℝ)) e| * |e i| := by
                rw [abs_mul, abs_mul]
        have hbd2 : |qR A e| * |(x i : ℝ)| ≤ F * δ ^ 2 * (X : ℝ) :=
          mul_le_mul hqe (hx_bdR i) (abs_nonneg _) (by positivity)
        have hbd3 : |bR A (fun j => (x j : ℝ)) e| * |e i| ≤ 2 * F * (X : ℝ) * δ * δ :=
          mul_le_mul hbe (he_bd i) (abs_nonneg _) (by positivity)
        have hltR : |(z i : ℝ)| < (X : ℝ) := by
          have hsum : |(z i : ℝ)| ≤ 3 * F * δ ^ 2 * (X : ℝ) := by linarith
          nlinarith
        have hltZ : |z i| < (X : ℤ) := by exact_mod_cast hltR
        omega
      exact Nat.find_min hP (by omega : X - 1 < X) ⟨z, hz_ne, hz_q, hz_lt⟩
  refine ⟨x, hx_ne, hx_q, fun i => ?_⟩
  have h1 : |x i| ≤ (X : ℤ) := hx_bd i
  have h2 : x i ^ 2 ≤ (X : ℤ) ^ 2 := by
    rw [← sq_abs (x i)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact le_trans h2 hX_bound

private lemma linear_part (n : ℕ) (a : Fin n → ℤ) (hn : 1 ≤ n) (ha : a ≠ 0) :
    (∃ x : Fin n → ℤ, x ≠ 0 ∧ ∑ i, a i * x i = 0 ∧ ∀ i, |x i| ^ (n - 1) ≤ ∑ j, |a j|) ↔
    2 ≤ n := by
  constructor
  · rintro ⟨x, hx, hsum, _⟩
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have ha0 : a 0 ≠ 0 := fun h => ha (funext fun i => by fin_cases i; exact h)
    have hsum' : a 0 * x 0 = 0 := by simpa using hsum
    have hx0 : x 0 = 0 := (mul_eq_zero.mp hsum').resolve_left ha0
    exact hx (funext fun i => by fin_cases i; exact hx0)
  · intro hn2
    set S : ℕ := ∑ j, (a j).natAbs with hS_def
    have hS_int : (S : ℤ) = ∑ j, |a j| := by
      rw [hS_def]; push_cast; rfl
    have hS_pos : 1 ≤ S := by
      have ⟨j, hj⟩ : ∃ j, a j ≠ 0 := Function.ne_iff.mp ha
      have h1 : 1 ≤ (a j).natAbs := Int.natAbs_pos.mpr hj
      have h2 : (a j).natAbs ≤ S :=
        Finset.single_le_sum (f := fun j => (a j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hexB : ∃ B : ℕ, 1 ≤ B ∧ B ^ (n - 1) ≤ S ∧ S < (B + 1) ^ (n - 1) := by
      have hpow_ex : ∃ m : ℕ, S < m ^ (n - 1) := by
        refine ⟨S + 1, ?_⟩
        calc S < S + 1 := Nat.lt_succ_self S
          _ = (S + 1) ^ 1 := (pow_one _).symm
          _ ≤ (S + 1) ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      classical
      let m := Nat.find hpow_ex
      have hm : S < m ^ (n - 1) := Nat.find_spec hpow_ex
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with h0 | h1
        · simp [h0, zero_pow (by omega : n - 1 ≠ 0)] at hm
        · simp [h1] at hm; omega
      refine ⟨m - 1, by omega, ?_, by rwa [Nat.sub_add_cancel (by omega)]⟩
      by_contra hlt
      exact Nat.find_min hpow_ex (by omega : m - 1 < m) (by omega)
    obtain ⟨B, hB_pos, hB_le, hB_gt⟩ := hexB
    let P : ℤ := ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ a i), a i
    let N : ℤ := ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ a i), (-a i)
    have hPN : P + N = (S : ℤ) := by
      rw [hS_int]
      have h1 : P = ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ a i), |a i| :=
        Finset.sum_congr rfl fun i hi => (abs_of_nonneg (Finset.mem_filter.mp hi).2).symm
      have h2 : N = ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ a i), |a i| :=
        Finset.sum_congr rfl fun i hi =>
          (abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)).symm
      rw [h1, h2]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ a i) (fun i => |a i|)
    let dom := Fin n → Fin (B + 1)
    let cod := Fin (S * B + 1)
    let f : dom → cod := fun y =>
      let val : ℤ := (∑ i, a i * (y i : ℤ)) + N * (B : ℤ)
      have hlo : 0 ≤ val := by
        have hsum_lo : -N * (B : ℤ) ≤ ∑ i, a i * (y i : ℤ) := by
          have : ∑ i, a i * (y i : ℤ) =
              (∑ i ∈ Finset.univ.filter (fun i => 0 ≤ a i), a i * (y i : ℤ)) +
              (∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ a i), a i * (y i : ℤ)) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          rw [this]
          have ha1 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ a i), a i * (y i : ℤ) :=
            Finset.sum_nonneg fun i hi =>
              mul_nonneg (Finset.mem_filter.mp hi).2 (Int.natCast_nonneg _)
          have ha2 : -N * (B : ℤ) ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ a i), a i * (y i : ℤ) := by
            dsimp [N]
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun i hi => ?_
            have hai : a i < 0 := lt_of_not_ge (Finset.mem_filter.mp hi).2
            have hyi : (y i : ℤ) ≤ (B : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y i).isLt
            nlinarith
          linarith
        dsimp [val]; linarith
      have hhi : val ≤ (S : ℤ) * (B : ℤ) := by
        have hsum_hi : ∑ i, a i * (y i : ℤ) ≤ P * (B : ℤ) := by
          have : ∑ i, a i * (y i : ℤ) =
              (∑ i ∈ Finset.univ.filter (fun i => 0 ≤ a i), a i * (y i : ℤ)) +
              (∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ a i), a i * (y i : ℤ)) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          rw [this]
          have ha1 : ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ a i), a i * (y i : ℤ) ≤ P * (B : ℤ) := by
            dsimp [P]
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun i hi => ?_
            have hai : 0 ≤ a i := (Finset.mem_filter.mp hi).2
            have hyi : (y i : ℤ) ≤ (B : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y i).isLt
            nlinarith
          have ha2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ a i), a i * (y i : ℤ) ≤ 0 :=
            Finset.sum_nonpos fun i hi =>
              mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2))
                (Int.natCast_nonneg _)
          linarith
        dsimp [val]; nlinarith [hPN]
      ⟨val.toNat, by
        have h1 : (val.toNat : ℤ) = val := Int.toNat_of_nonneg hlo
        have h2 : (val.toNat : ℤ) ≤ (S * B : ℕ) := by rw [h1]; push_cast; exact hhi
        have h3 : val.toNat ≤ S * B := by exact_mod_cast h2
        omega⟩
    have hcard : Fintype.card cod < Fintype.card dom := by
      simp only [dom, cod, Fintype.card_fun, Fintype.card_fin]
      have h1 : S ≤ (B + 1) ^ (n - 1) - 1 := by omega
      have h2 : S * B + 1 ≤ ((B + 1) ^ (n - 1) - 1) * B + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_right B h1) 1
      have h3 : ((B + 1) ^ (n - 1) - 1) * B + 1 ≤ (B + 1) ^ (n - 1) * B := by
        rw [Nat.sub_mul, one_mul]
        have hge : B ≤ (B + 1) ^ (n - 1) * B :=
          Nat.le_mul_of_pos_left B (pow_pos (by omega) _)
        omega
      have h4 : (B + 1) ^ (n - 1) * B < (B + 1) ^ (n - 1) * (B + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self B) (pow_pos (by omega) _)
      have h5 : (B + 1) ^ (n - 1) * (B + 1) = (B + 1) ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      omega
    obtain ⟨y, z, hyz, hfyz⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hval_eq : (∑ i, a i * (y i : ℤ)) = ∑ i, a i * (z i : ℤ) := by
      have hval := congrArg Fin.val hfyz
      dsimp [f] at hval
      have hy_nn : 0 ≤ (∑ i, a i * (y i : ℤ)) + N * (B : ℤ) := by
        have hyi : ∀ i, 0 ≤ (y i : ℤ) ∧ (y i : ℤ) ≤ B := fun i =>
          ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.mp (y i).isLt⟩
        have : ∑ i, a i * (y i : ℤ) =
            (∑ i ∈ Finset.univ.filter (fun i => 0 ≤ a i), a i * (y i : ℤ)) +
            (∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ a i), a i * (y i : ℤ)) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [this]
        have ha1 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ a i), a i * (y i : ℤ) :=
          Finset.sum_nonneg fun i hi => mul_nonneg (Finset.mem_filter.mp hi).2 (hyi i).1
        have ha2 : -N * (B : ℤ) ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ a i), a i * (y i : ℤ) := by
          dsimp [N]; rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun i hi => ?_
          nlinarith [lt_of_not_ge (Finset.mem_filter.mp hi).2, (hyi i).2]
        linarith
      have hz_nn : 0 ≤ (∑ i, a i * (z i : ℤ)) + N * (B : ℤ) := by
        have hzi : ∀ i, 0 ≤ (z i : ℤ) ∧ (z i : ℤ) ≤ B := fun i =>
          ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.mp (z i).isLt⟩
        have : ∑ i, a i * (z i : ℤ) =
            (∑ i ∈ Finset.univ.filter (fun i => 0 ≤ a i), a i * (z i : ℤ)) +
            (∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ a i), a i * (z i : ℤ)) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [this]
        have ha1 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ a i), a i * (z i : ℤ) :=
          Finset.sum_nonneg fun i hi => mul_nonneg (Finset.mem_filter.mp hi).2 (hzi i).1
        have ha2 : -N * (B : ℤ) ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ a i), a i * (z i : ℤ) := by
          dsimp [N]; rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun i hi => ?_
          nlinarith [lt_of_not_ge (Finset.mem_filter.mp hi).2, (hzi i).2]
        linarith
      have hcast : (((∑ i, a i * (y i : ℤ)) + N * (B : ℤ)).toNat : ℤ) =
          (((∑ i, a i * (z i : ℤ)) + N * (B : ℤ)).toNat : ℤ) := by exact_mod_cast hval
      rw [Int.toNat_of_nonneg hy_nn, Int.toNat_of_nonneg hz_nn] at hcast
      linarith
    refine ⟨fun i => (y i : ℤ) - (z i : ℤ), ?_, ?_, ?_⟩
    · intro h0
      apply hyz
      funext i
      apply Fin.ext
      have := congrFun h0 i
      dsimp at this
      omega
    · simp only [mul_sub, Finset.sum_sub_distrib, hval_eq, sub_self]
    · intro i
      have hy1 := (y i).isLt
      have hz1 := (z i).isLt
      have habs : |(y i : ℤ) - (z i : ℤ)| ≤ (B : ℤ) := by
        rw [abs_le]; constructor <;> omega
      rw [← hS_int]
      exact le_trans (pow_le_pow_left₀ (abs_nonneg _) habs (n - 1)) (by exact_mod_cast hB_le)

theorem main_proof :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.det ≠ 0 →
      (HasBoundedZero A ↔ HasZero A ℤ) ∧
      (HasseMinkowski → (HasBoundedZero A ↔ HasLocalZeros A))) ∧
    (∀ (n : ℕ) (a : Fin n → ℤ), 1 ≤ n → a ≠ 0 →
      ((∃ x : Fin n → ℤ, x ≠ 0 ∧ ∑ i, a i * x i = 0 ∧ ∀ i, |x i| ^ (n - 1) ≤ ∑ j, |a j|) ↔ 2 ≤ n)) := by
  refine ⟨fun n A hdet => ?_, linear_part⟩
  have h1 : HasBoundedZero A ↔ HasZero A ℤ :=
    ⟨fun ⟨x, hx, hq, _⟩ => ⟨x, hx, hq⟩, hasBoundedZero_of_hasZero A hdet⟩
  exact ⟨h1, fun hHM => h1.trans (hHM n A hdet)⟩

end OMA.P_mo_280031_c2

theorem OMA.solution : type_of% @OMA.S_mo_280031_c2.main :=
  OMA.P_mo_280031_c2.main_proof
