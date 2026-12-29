import OMAStatements.S_mo_219488_c2

namespace OMA.P_mo_219488_c2

open OMA.S_mo_219488_c2
open scoped Matrix.Norms.Frobenius
open MeasureTheory Filter

private lemma comm_J_apply {n : Type} [Fintype n] (B : Matrix n n ℝ) (hB : B.IsSymm) (i j : n) :
    ⁅B, J n⁆ i j = (∑ k, B i k) - (∑ k, B j k) := by
  change (B * J n - J n * B) i j = (∑ k, B i k) - (∑ k, B j k)
  simp only [Matrix.sub_apply, Matrix.mul_apply, J, Matrix.of_apply, mul_one, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := congr_fun (congr_fun hB j) k
  exact this

private lemma frobenius_norm_sq {n : Type} [Fintype n] (M : Matrix n n ℝ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : n, ∑ j : n, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

private lemma comm_J_norm_sq {n : Type} [Fintype n] (B : Matrix n n ℝ) (hB : B.IsSymm) :
    ‖⁅B, J n⁆‖ ^ 2 = E (fun x y => x * y) B := by
  rw [frobenius_norm_sq]
  have hterm : ∀ i j : n, (⁅B, J n⁆ i j) ^ 2 =
      (∑ k, B i k) ^ 2 - 2 * ((∑ k, B i k) * (∑ l, B j l)) + (∑ l, B j l) ^ 2 := fun i j => by
    rw [comm_J_apply B hB i j]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have h1 : ∑ i : n, (∑ k, B i k) ^ 2 = ∑ i, ∑ k, ∑ l, B i k * B i l := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, Finset.sum_mul_sum]
  have h2 : ∑ i : n, (∑ k, B i k) * (∑ j : n, ∑ l, B j l) =
      ∑ i, ∑ j, ∑ k, ∑ l, B i k * B j l := by
    rw [← Finset.sum_mul, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul_sum]
  rw [h1, h2]
  unfold E
  ring

private lemma isSymm_of_posDef {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosDef) : A.IsSymm := by
  have h := hA.isHermitian
  ext i j
  have hij := congr_fun (congr_fun h i) j
  simpa [Matrix.conjTranspose_apply] using hij

private lemma isSymm_threshold {n : Type} (b : ℝ) {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (threshold b A).IsSymm := by
  ext i j
  simp [threshold, Matrix.map_apply, Matrix.transpose_apply, hA.apply i j]

private lemma isSymm_hadamardPow {n : Type} (p : ℕ) {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (hadamardPow A p).IsSymm := by
  ext i j
  simp [hadamardPow, Matrix.map_apply, Matrix.transpose_apply, hA.apply i j]

private lemma threshold_mul (b x y : ℝ) :
    (if b < x then x else 0) * (if b < y then y else 0) =
      if b < min x y then x * y else 0 := by
  by_cases hx : b < x <;> by_cases hy : b < y <;> simp [hx, hy]

private lemma intervalIntegrable_step (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    IntervalIntegrable (fun b : ℝ => if b < min x y then x * y else 0) volume (-1) 1 := by
  set c : ℝ := min x y
  have hxc := abs_le.mp hx
  have hyc := abs_le.mp hy
  have h1 : (-1 : ℝ) ≤ c := le_min hxc.1 hyc.1
  have h2 : c ≤ 1 := min_le_of_left_le hxc.2
  have hleft : IntervalIntegrable (fun b : ℝ => if b < c then x * y else 0) volume (-1) c := by
    refine (intervalIntegrable_const (c := x * y)).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (show ∀ᵐ b ∂volume, b ≠ c by simp [ae_iff])] with b hb hne
    rw [Set.uIoc_of_le h1] at hb
    have : b < c := lt_of_le_of_ne hb.2 hne
    simp [this]
  have hright : IntervalIntegrable (fun b : ℝ => if b < c then x * y else 0) volume c 1 := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
    intro b hb
    rw [Set.uIoc_of_le h2] at hb
    simp [not_lt.mpr hb.1.le]
  exact hleft.trans hright

private lemma integral_step (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ∫ b in (-1 : ℝ)..1, (if b < min x y then x * y else 0) = x * y * (1 + min x y) := by
  set c : ℝ := min x y
  have hxc := abs_le.mp hx
  have hyc := abs_le.mp hy
  have h1 : (-1 : ℝ) ≤ c := le_min hxc.1 hyc.1
  have h2 : c ≤ 1 := min_le_of_left_le hxc.2
  have hleft_int : IntervalIntegrable (fun b : ℝ => if b < c then x * y else 0) volume (-1) c := by
    refine (intervalIntegrable_const (c := x * y)).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (show ∀ᵐ b ∂volume, b ≠ c by simp [ae_iff])] with b hb hne
    rw [Set.uIoc_of_le h1] at hb
    have : b < c := lt_of_le_of_ne hb.2 hne
    simp [this]
  have hright_int : IntervalIntegrable (fun b : ℝ => if b < c then x * y else 0) volume c 1 := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
    intro b hb
    rw [Set.uIoc_of_le h2] at hb
    simp [not_lt.mpr hb.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hright_int]
  have hL : ∫ b in (-1 : ℝ)..c, (if b < c then x * y else 0) = ∫ _ in (-1 : ℝ)..c, x * y := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ b ∂volume, b ≠ c by simp [ae_iff]] with b hne hb
    rw [Set.uIoc_of_le h1] at hb
    have : b < c := lt_of_le_of_ne hb.2 hne
    simp [this]
  have hR : ∫ b in c..1, (if b < c then x * y else 0) = ∫ _ in c..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr ?_
    intro b hb
    rw [Set.uIcc_of_le h2] at hb
    simp [not_lt.mpr hb.1]
  rw [hL, hR, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp [smul_eq_mul]
  ring

private lemma abs_offdiag_lt_avg {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosDef) {i j : n} (hij : i ≠ j) :
    |A i j| < (A i i + A j j) / 2 := by
  have hsymm : A j i = A i j := (isSymm_of_posDef hA).apply i j
  have eval_quad : ∀ s : ℝ,
      let v : n → ℝ := Pi.single i 1 + s • Pi.single j 1
      star v ⬝ᵥ A.mulVec v = A i i + 2 * s * A i j + s ^ 2 * A j j := by
    intro s v
    simp only [v, star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      single_dotProduct, Matrix.mulVec_single, MulOpposite.op_one, one_mul, one_smul,
      Matrix.col_apply, hsymm]
    ring
  have hpos : ∀ s : ℝ, 0 < A i i + 2 * s * A i j + s ^ 2 * A j j := by
    intro s
    have hv : (Pi.single i (1 : ℝ) + s • Pi.single j (1 : ℝ)) ≠ 0 := by
      intro h0
      have := congr_fun h0 i
      simp [hij] at this
    rw [← eval_quad s]
    exact hA.dotProduct_mulVec_pos hv
  have h1 := hpos (-1)
  have h2 := hpos 1
  rw [abs_lt]
  constructor <;> linarith

private lemma hasSum_comm_hadamard {n : Type} [Fintype n] (B : Matrix n n ℝ) (hB : B.IsSymm)
    (hlt : ∀ i j, |B i j| < 1) :
    HasSum (fun p : ℕ => ‖⁅hadamardPow B (p + 1), J n⁆‖ ^ 2)
      (E (fun x y => x * y / (1 - x * y)) B) := by
  have hpow : ∀ (x y : ℝ), |x| < 1 → |y| < 1 →
      HasSum (fun p : ℕ => x ^ (p + 1) * y ^ (p + 1)) (x * y / (1 - x * y)) := by
    intro x y hx hy
    have hxy : |x * y| < 1 := by
      rw [abs_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg x) hx (le_of_lt hy)
    have hg := (hasSum_geometric_of_abs_lt_one hxy).mul_left (x * y)
    have heq : (fun p : ℕ => x * y * (x * y) ^ p) = (fun p : ℕ => x ^ (p + 1) * y ^ (p + 1)) := by
      ext p; rw [mul_pow, pow_succ, pow_succ]; ring
    rw [heq] at hg
    simpa [div_eq_mul_inv] using hg
  have h1 : HasSum (fun p : ℕ => ∑ i : n, ∑ k : n, ∑ l : n, B i k ^ (p + 1) * B i l ^ (p + 1))
      (∑ i : n, ∑ k : n, ∑ l : n, B i k * B i l / (1 - B i k * B i l)) :=
    hasSum_sum fun i _ => hasSum_sum fun k _ => hasSum_sum fun l _ =>
      hpow _ _ (hlt i k) (hlt i l)
  have h2 : HasSum (fun p : ℕ => ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
        B i k ^ (p + 1) * B j l ^ (p + 1))
      (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n, B i k * B j l / (1 - B i k * B j l)) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => hasSum_sum fun k _ => hasSum_sum fun l _ =>
      hpow _ _ (hlt i k) (hlt j l)
  have hE := (h1.mul_left (2 * (Fintype.card n : ℝ))).sub (h2.mul_left 2)
  have hfun : (fun p : ℕ => ‖⁅hadamardPow B (p + 1), J n⁆‖ ^ 2) =
      fun p : ℕ => 2 * (Fintype.card n : ℝ) *
        (∑ i : n, ∑ k : n, ∑ l : n, B i k ^ (p + 1) * B i l ^ (p + 1)) -
        2 * ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n, B i k ^ (p + 1) * B j l ^ (p + 1) := by
    ext p
    rw [comm_J_norm_sq _ (isSymm_hadamardPow (p + 1) hB)]
    simp [E, hadamardPow, Matrix.map_apply]
  rw [hfun]
  exact hE

private lemma intervalIntegrable_finset_sum' {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume (-1) 1) :
    IntervalIntegrable (fun b : ℝ => ∑ i ∈ s, f i b) volume (-1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume (-1) 1) :
    ∫ b in (-1 : ℝ)..1, (∑ i ∈ s, f i b) = ∑ i ∈ s, ∫ b in (-1 : ℝ)..1, f i b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s))
      (intervalIntegrable_finset_sum' s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma part1 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.PosDef) (hbnd : ∀ i j, |A i j| ≤ 1) :
    IntervalIntegrable (fun b : ℝ => ‖⁅threshold b A, J n⁆‖ ^ 2) volume (-1) 1 ∧
      ∫ b in (-1 : ℝ)..1, ‖⁅threshold b A, J n⁆‖ ^ 2 =
        E (fun x y => x * y * (1 + min x y)) A := by
  have hsymm := isSymm_of_posDef hA
  have hfun : (fun b : ℝ => ‖⁅threshold b A, J n⁆‖ ^ 2) =
      fun b : ℝ => 2 * (Fintype.card n : ℝ) *
        (∑ i : n, ∑ k : n, ∑ l : n,
          if b < min (A i k) (A i l) then A i k * A i l else 0) -
        2 * ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
          if b < min (A i k) (A j l) then A i k * A j l else 0 := by
    ext b
    rw [comm_J_norm_sq _ (isSymm_threshold b hsymm)]
    simp only [E, threshold, Matrix.map_apply, threshold_mul]
  rw [hfun]
  have hi1 : ∀ i k l : n, IntervalIntegrable
      (fun b : ℝ => if b < min (A i k) (A i l) then A i k * A i l else 0) volume (-1) 1 :=
    fun i k l => intervalIntegrable_step _ _ (hbnd i k) (hbnd i l)
  have hi2 : ∀ i j k l : n, IntervalIntegrable
      (fun b : ℝ => if b < min (A i k) (A j l) then A i k * A j l else 0) volume (-1) 1 :=
    fun i j k l => intervalIntegrable_step _ _ (hbnd i k) (hbnd j l)
  have hS1_k : ∀ i k : n, IntervalIntegrable
      (fun b : ℝ => ∑ l : n, if b < min (A i k) (A i l) then A i k * A i l else 0) volume (-1) 1 :=
    fun i k => intervalIntegrable_finset_sum' _ _ fun l _ => hi1 i k l
  have hS1_i : ∀ i : n, IntervalIntegrable
      (fun b : ℝ => ∑ k : n, ∑ l : n, if b < min (A i k) (A i l) then A i k * A i l else 0) volume (-1) 1 :=
    fun i => intervalIntegrable_finset_sum' _ _ fun k _ => hS1_k i k
  have hS1 : IntervalIntegrable
      (fun b : ℝ => ∑ i : n, ∑ k : n, ∑ l : n,
        if b < min (A i k) (A i l) then A i k * A i l else 0) volume (-1) 1 :=
    intervalIntegrable_finset_sum' _ _ fun i _ => hS1_i i
  have hS2_k : ∀ i j k : n, IntervalIntegrable
      (fun b : ℝ => ∑ l : n, if b < min (A i k) (A j l) then A i k * A j l else 0) volume (-1) 1 :=
    fun i j k => intervalIntegrable_finset_sum' _ _ fun l _ => hi2 i j k l
  have hS2_j : ∀ i j : n, IntervalIntegrable
      (fun b : ℝ => ∑ k : n, ∑ l : n, if b < min (A i k) (A j l) then A i k * A j l else 0) volume (-1) 1 :=
    fun i j => intervalIntegrable_finset_sum' _ _ fun k _ => hS2_k i j k
  have hS2_i : ∀ i : n, IntervalIntegrable
      (fun b : ℝ => ∑ j : n, ∑ k : n, ∑ l : n, if b < min (A i k) (A j l) then A i k * A j l else 0) volume (-1) 1 :=
    fun i => intervalIntegrable_finset_sum' _ _ fun j _ => hS2_j i j
  have hS2 : IntervalIntegrable
      (fun b : ℝ => ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
        if b < min (A i k) (A j l) then A i k * A j l else 0) volume (-1) 1 :=
    intervalIntegrable_finset_sum' _ _ fun i _ => hS2_i i
  constructor
  · exact (hS1.const_mul _).sub (hS2.const_mul _)
  · rw [intervalIntegral.integral_sub (hS1.const_mul _) (hS2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hI1 : ∫ b in (-1 : ℝ)..1, ∑ i : n, ∑ k : n, ∑ l : n,
        (if b < min (A i k) (A i l) then A i k * A i l else 0) =
        ∑ i : n, ∑ k : n, ∑ l : n, A i k * A i l * (1 + min (A i k) (A i l)) := by
      rw [integral_finset_sum' _ _ fun i _ => hS1_i i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum' _ _ fun k _ => hS1_k i k]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finset_sum' _ _ fun l _ => hi1 i k l]
      refine Finset.sum_congr rfl fun l _ => integral_step _ _ (hbnd i k) (hbnd i l)
    have hI2 : ∫ b in (-1 : ℝ)..1, ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
        (if b < min (A i k) (A j l) then A i k * A j l else 0) =
        ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n, A i k * A j l * (1 + min (A i k) (A j l)) := by
      rw [integral_finset_sum' _ _ fun i _ => hS2_i i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum' _ _ fun j _ => hS2_j i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finset_sum' _ _ fun k _ => hS2_k i j k]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finset_sum' _ _ fun l _ => hi2 i j k l]
      refine Finset.sum_congr rfl fun l _ => integral_step _ _ (hbnd i k) (hbnd j l)
    rw [hI1, hI2]
    rfl

private lemma part2 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.PosDef) (hdiag : ∀ i, A i i < 1) :
    HasSum (fun p : ℕ => ‖⁅hadamardPow A (p + 1), J n⁆‖ ^ 2)
      (E (fun x y => x * y / (1 - x * y)) A) := by
  refine hasSum_comm_hadamard A (isSymm_of_posDef hA) fun i j => ?_
  by_cases hij : i = j
  · subst hij
    rw [abs_of_pos hA.diag_pos]
    exact hdiag i
  · linarith [abs_offdiag_lt_avg hA hij, hdiag i, hdiag j]

private lemma part3 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.PosDef) (hdiag : ∀ i, A i i = 1) :
    HasSum (fun p : ℕ => ‖⁅hadamardPow A (p + 1), J n⁆‖ ^ 2)
      (E (fun x y => x * y / (1 - x * y)) (A - 1)) := by
  have hsymm : (A - 1).IsSymm := by
    have h := isSymm_of_posDef hA
    ext i j
    by_cases h' : i = j
    · subst h'; rfl
    · simp [Matrix.transpose_apply, Matrix.sub_apply, h', Ne.symm h', h.apply i j]
  have hlt : ∀ i j, |(A - 1) i j| < 1 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.sub_apply, hdiag i]
    · have h := abs_offdiag_lt_avg hA hij
      rw [hdiag i, hdiag j] at h
      simpa [Matrix.sub_apply, Matrix.one_apply, hij] using (by linarith : |A i j| < 1)
  have hcomm : ∀ p : ℕ, ⁅hadamardPow A (p + 1), J n⁆ = ⁅hadamardPow (A - 1) (p + 1), J n⁆ := by
    intro p
    have hmat : hadamardPow A (p + 1) = (1 : Matrix n n ℝ) + hadamardPow (A - 1) (p + 1) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hadamardPow, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, hdiag i]
      · simp [hadamardPow, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, hij]
    rw [hmat]
    change (1 + hadamardPow (A - 1) (p + 1)) * J n - J n * (1 + hadamardPow (A - 1) (p + 1)) =
      hadamardPow (A - 1) (p + 1) * J n - J n * hadamardPow (A - 1) (p + 1)
    noncomm_ring
  simp_rw [hcomm]
  exact hasSum_comm_hadamard (A - 1) hsymm hlt

private lemma part4 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.PosDef) (hbnd : ∀ i j, |A i j| ≤ 1)
    (h1 : ∃ i, A i i = 1) (h2 : ∃ j, A j j < 1) :
    ¬ Summable fun p : ℕ => ‖⁅hadamardPow A (p + 1), J n⁆‖ ^ 2 := by
  intro hs
  rcases h1 with ⟨i, hi⟩
  rcases h2 with ⟨j, hj⟩
  have hsymm := isSymm_of_posDef hA
  have hpow_lim : ∀ a b : n,
      Tendsto (fun p : ℕ => (A a b) ^ (p + 1)) atTop
        (nhds (if a = b ∧ A a a = 1 then (1 : ℝ) else 0)) := by
    intro a b
    by_cases h : a = b ∧ A a a = 1
    · rcases h with ⟨rfl, ha⟩
      simp [ha]
    · simp only [h, ↓reduceIte]
      have hlt : |A a b| < 1 := by
        by_cases hab : a = b
        · subst hab
          have ha_ne : A a a ≠ 1 := fun ha => h ⟨rfl, ha⟩
          have ha_pos : 0 < A a a := hA.diag_pos
          have ha_le : A a a ≤ 1 := by linarith [(abs_le.mp (hbnd a a)).2]
          rw [abs_of_pos ha_pos]
          exact lt_of_le_of_ne ha_le ha_ne
        · have havg := abs_offdiag_lt_avg hA hab
          have ha_le : A a a ≤ 1 := (abs_le.mp (hbnd a a)).2
          have hb_le : A b b ≤ 1 := (abs_le.mp (hbnd b b)).2
          linarith
      exact (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).comp (tendsto_add_atTop_nat 1)
  have hentry_lim : Tendsto (fun p : ℕ => ⁅hadamardPow A (p + 1), J n⁆ i j) atTop (nhds 1) := by
    have heq : (fun p : ℕ => ⁅hadamardPow A (p + 1), J n⁆ i j) =
        fun p : ℕ => (∑ k : n, (A i k) ^ (p + 1)) - ∑ k : n, (A j k) ^ (p + 1) := by
      ext p
      rw [comm_J_apply _ (isSymm_hadamardPow (p + 1) hsymm)]
      simp [hadamardPow, Matrix.map_apply]
    rw [heq]
    have hsi := tendsto_finsetSum Finset.univ fun k _ => hpow_lim i k
    have hsj := tendsto_finsetSum Finset.univ fun k _ => hpow_lim j k
    have hsub := hsi.sub hsj
    have hval : (∑ k : n, if i = k ∧ A i i = 1 then (1 : ℝ) else 0) -
        (∑ k : n, if j = k ∧ A j j = 1 then (1 : ℝ) else 0) = 1 := by
      have hj_ne : A j j ≠ 1 := ne_of_lt hj
      simp [hi, hj_ne]
    rwa [hval] at hsub
  have hsq_one : Tendsto (fun p : ℕ => (⁅hadamardPow A (p + 1), J n⁆ i j) ^ 2) atTop (nhds 1) := by
    simpa using hentry_lim.pow 2
  have hsq_zero : Tendsto (fun p : ℕ => (⁅hadamardPow A (p + 1), J n⁆ i j) ^ 2) atTop (nhds 0) := by
    refine squeeze_zero (fun p => sq_nonneg _) (fun p => ?_) hs.tendsto_atTop_zero
    rw [frobenius_norm_sq]
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (⁅hadamardPow A (p + 1), J n⁆ a b) ^ 2)
      (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun b => (⁅hadamardPow A (p + 1), J n⁆ i b) ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ j)
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hsq_zero hsq_one
  norm_num at h01

end OMA.P_mo_219488_c2

theorem OMA.solution : type_of% @OMA.S_mo_219488_c2.main := by
  intro n _ _ A hA hbnd
  exact ⟨OMA.P_mo_219488_c2.part1 A hA hbnd,
    OMA.P_mo_219488_c2.part2 A hA,
    OMA.P_mo_219488_c2.part3 A hA,
    OMA.P_mo_219488_c2.part4 A hA hbnd⟩
