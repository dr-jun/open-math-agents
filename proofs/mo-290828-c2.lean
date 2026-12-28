import OMAStatements.S_mo_290828_c2

-- Problem: The largest eigenvalue of a symmetric Bernoulli matrix, divided by n
-- Source: https://mathoverflow.net/questions/290828

open MeasureTheory ProbabilityTheory Filter Topology Matrix

namespace OMA.P_mo_290828_c2

open OMA.S_mo_290828_c2

/-- Canonical type of undirected edges (pairs `(i, j)` with `i < j`) on `Fin n`. -/
private abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

/-- Canonical undirected edge associated to two distinct vertices. -/
private def mkEdge {n : ℕ} (i j : Fin n) (h : i ≠ j) : Edge n :=
  ⟨(min i j, max i j), min_lt_max.mpr h⟩

/-- Off-diagonal centered matrix `E ω i j = if i = j then 0 else X ω i j - p`. -/
private def centeredMat {n : ℕ} (p : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 0 else A i j - p

private lemma isHerm_of_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsSymm) :
    A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h

/-- `largestEigenvalue A` is attained by some eigenvalue and dominates all eigenvalues. -/
private lemma exists_eigenvalue_eq_largest {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∃ k₀ : Fin n, hA.eigenvalues k₀ = largestEigenvalue A ∧
      ∀ k : Fin n, hA.eigenvalues k ≤ largestEigenvalue A := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hspec : spectrum ℝ A = Set.range hA.eigenvalues := hA.spectrum_real_eq_range_eigenvalues
  have hfin : (Set.range hA.eigenvalues).Finite := Set.finite_range _
  have hne : (Set.range hA.eigenvalues).Nonempty := Set.range_nonempty _
  have hmem : largestEigenvalue A ∈ Set.range hA.eigenvalues := by
    change sSup (spectrum ℝ A) ∈ _
    rw [hspec]
    exact hfin.isClosed.csSup_mem hne hfin.bddAbove
  obtain ⟨k₀, hk₀⟩ := hmem
  refine ⟨k₀, hk₀, fun k => ?_⟩
  change hA.eigenvalues k ≤ sSup (spectrum ℝ A)
  rw [hspec]
  exact le_csSup hfin.bddAbove ⟨k, rfl⟩

/-- Rayleigh quotient upper bound: `vᵀ A v ≤ λ_max(A) * vᵀ v`. -/
private lemma dotProduct_mulVec_le_largest {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (v : Fin n → ℝ) :
    dotProduct v (A *ᵥ v) ≤ largestEigenvalue A * dotProduct v v := by
  obtain ⟨k₀, _, hle⟩ := exists_eigenvalue_eq_largest hn hA
  set U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary.1
  have hU_spec : A = U * diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hU_mul_star : U * star U = 1 := by
    simp [U]
  have hstar_eq : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  set w : Fin n → ℝ := star U *ᵥ v
  have hww : dotProduct w w = dotProduct v v := by
    calc dotProduct w w
        = dotProduct (v ᵥ* U) w := by rw [← Matrix.mulVec_transpose, ← hstar_eq]
      _ = dotProduct v (U *ᵥ w) := by rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct v ((U * star U) *ᵥ v) := by simp [w, Matrix.mulVec_mulVec]
      _ = dotProduct v v := by rw [hU_mul_star, Matrix.one_mulVec]
  have hquad : dotProduct v (A *ᵥ v) = ∑ k : Fin n, hA.eigenvalues k * (w k) ^ 2 := by
    calc dotProduct v (A *ᵥ v)
        = dotProduct v ((U * diagonal hA.eigenvalues * star U) *ᵥ v) := by
          conv_lhs => rw [hU_spec]
      _ = dotProduct v (U *ᵥ (diagonal hA.eigenvalues *ᵥ w)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = dotProduct (v ᵥ* U) (diagonal hA.eigenvalues *ᵥ w) := by
          rw [Matrix.dotProduct_mulVec]
      _ = dotProduct w (diagonal hA.eigenvalues *ᵥ w) := by
          rw [← Matrix.mulVec_transpose, ← hstar_eq]
      _ = ∑ k : Fin n, hA.eigenvalues k * (w k) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
  calc dotProduct v (A *ᵥ v)
      = ∑ k : Fin n, hA.eigenvalues k * (w k) ^ 2 := hquad
    _ ≤ ∑ k : Fin n, largestEigenvalue A * (w k) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_right (hle k) (sq_nonneg _)
    _ = largestEigenvalue A * ∑ k : Fin n, (w k) ^ 2 := by rw [← Finset.mul_sum]
    _ = largestEigenvalue A * dotProduct w w := by
        congr 1; simp only [dotProduct, sq]
    _ = largestEigenvalue A * dotProduct v v := by rw [hww]

/-- Existence of a unit eigenvector achieving `largestEigenvalue A`. -/
private lemma exists_unit_vec_eq_largest {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∃ v : Fin n → ℝ, dotProduct v v = 1 ∧ dotProduct v (A *ᵥ v) = largestEigenvalue A := by
  obtain ⟨k₀, hk₀, _⟩ := exists_eigenvalue_eq_largest hn hA
  refine ⟨⇑(hA.eigenvectorBasis k₀), ?_, ?_⟩
  · have hnorm : ‖hA.eigenvectorBasis k₀‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k₀
    have h1 : inner ℝ (hA.eigenvectorBasis k₀) (hA.eigenvectorBasis k₀) = 1 := by
      rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [dotProduct_comm] using h1
  · rw [← hk₀, hA.eigenvalues_eq k₀]
    simp

/-- For a real symmetric matrix of positive size, `λ_max(A)^4 ≤ trace (A^4)` and `0 ≤ trace (A^4)`. -/
private lemma trace_pow_four_eq_sum_eigenvalues {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (A ^ 4).trace = ∑ k : Fin n, (hA.eigenvalues k) ^ 4 := by
  set U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary.1
  set D : Matrix (Fin n) (Fin n) ℝ := diagonal hA.eigenvalues
  have hU_spec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hstar_U : star U * U = 1 := by
    simp [U]
  have hpow : A ^ 4 = U * D ^ 4 * star U := by
    rw [hU_spec]
    calc (U * D * star U) ^ 4
        = (U * D * star U) * (U * D * star U) * (U * D * star U) * (U * D * star U) := by
          simp [pow_succ, pow_zero]
      _ = U * D * (star U * U) * D * (star U * U) * D * (star U * U) * D * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (D * D * D * D) * star U := by
          rw [hstar_U]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * D ^ 4 * star U := by
          simp [pow_succ, pow_zero, Matrix.mul_assoc]
  rw [hpow, Matrix.trace_mul_cycle, hstar_U, Matrix.one_mul]
  simp [D, Matrix.diagonal_pow, Matrix.trace_diagonal]

private lemma largest_pow_four_le_trace_pow_four {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (largestEigenvalue A) ^ 4 ≤ (A ^ 4).trace := by
  obtain ⟨k₀, hk₀, _⟩ := exists_eigenvalue_eq_largest hn hA
  rw [trace_pow_four_eq_sum_eigenvalues hA, ← hk₀]
  exact Finset.single_le_sum (f := fun k => (hA.eigenvalues k) ^ 4)
    (fun k _ => by positivity) (Finset.mem_univ k₀)

private lemma trace_pow_four_nonneg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    0 ≤ (A ^ 4).trace := by
  rw [trace_pow_four_eq_sum_eigenvalues hA]
  exact Finset.sum_nonneg fun k _ => by positivity

/-- Lower bound on `λ_max(X) / n` from the all-ones vector. -/
private lemma largest_div_ge_of_symm_diag {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hAs : A.IsSymm) (hdiag : ∀ i, A i i = 1) (p : ℝ) :
    p + (1 - p) / n + (2 / (n : ℝ) ^ 2) * ∑ e : Edge n, (A e.1.1 e.1.2 - p) ≤
      largestEigenvalue A / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hray := dotProduct_mulVec_le_largest hn (isHerm_of_symm hAs) (fun _ => (1 : ℝ))
  have hvv : dotProduct (fun _ : Fin n => (1 : ℝ)) (fun _ : Fin n => (1 : ℝ)) = n := by
    simp [dotProduct]
  have hquad : dotProduct (fun _ : Fin n => (1 : ℝ)) (A *ᵥ (fun _ : Fin n => (1 : ℝ))) =
      ∑ i : Fin n, ∑ j : Fin n, A i j := by
    simp [dotProduct, Matrix.mulVec]
  rw [hvv, hquad] at hray
  have hdecomp : ∑ i : Fin n, ∑ j : Fin n, A i j =
      (n : ℝ) + ((n : ℝ) ^ 2 - n) * p + 2 * ∑ e : Edge n, (A e.1.1 e.1.2 - p) := by
    have hsplit : ∀ i j : Fin n,
        A i j = (if i = j then (1 : ℝ) else p) + centeredMat p A i j := by
      intro i j; by_cases hij : i = j <;> simp [centeredMat, hij, hdiag]
    calc ∑ i : Fin n, ∑ j : Fin n, A i j
        = (∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else p)) +
          (∑ i : Fin n, ∑ j : Fin n, centeredMat p A i j) := by
          simp_rw [← Finset.sum_add_distrib, ← hsplit]
      _ = ((n : ℝ) + ((n : ℝ) ^ 2 - n) * p) +
          2 * ∑ e : Edge n, (A e.1.1 e.1.2 - p) := by
          congr 1
          · have h1 : ∀ i j : Fin n,
                (if i = j then (1 : ℝ) else p) = p + (if i = j then 1 - p else 0) := by
              intro i j; by_cases hij : i = j <;> simp [hij]
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          · have hE_zero : ∀ i : Fin n, centeredMat p A i i = 0 := fun i => by simp [centeredMat]
            have hE_symm : ∀ i j : Fin n, centeredMat p A j i = centeredMat p A i j := by
              intro i j
              by_cases hij : i = j
              · subst hij; rfl
              · simp [centeredMat, hij, Ne.symm hij, hAs.apply j i]
            have hlt : ∑ i : Fin n, ∑ j : Fin n, (if i < j then centeredMat p A i j else 0) =
                ∑ e : Edge n, (A e.1.1 e.1.2 - p) := by
              rw [← Fintype.sum_prod_type']
              rw [← Finset.sum_filter]
              symm
              refine Finset.sum_nbij (fun e => e.1) ?_ ?_ ?_ ?_
              · intro e _; simp [e.2]
              · intro e₁ _ e₂ _ h; exact Subtype.ext h
              · intro x hx
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                exact ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
              · intro e _; simp [centeredMat, ne_of_lt e.2]
            have hgt : ∑ i : Fin n, ∑ j : Fin n, (if j < i then centeredMat p A i j else 0) =
                ∑ i : Fin n, ∑ j : Fin n, (if i < j then centeredMat p A i j else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              by_cases h : i < j
              · simp [h, hE_symm i j]
              · simp [h]
            have htri : ∀ i j : Fin n,
                centeredMat p A i j =
                  (if i < j then centeredMat p A i j else 0) +
                  (if j < i then centeredMat p A i j else 0) := by
              intro i j
              rcases lt_trichotomy i j with h | h | h
              · simp [h, not_lt_of_gt h]
              · subst h; simp [hE_zero]
              · simp [h, not_lt_of_gt h]
            calc ∑ i : Fin n, ∑ j : Fin n, centeredMat p A i j
                = (∑ i : Fin n, ∑ j : Fin n, (if i < j then centeredMat p A i j else 0)) +
                  (∑ i : Fin n, ∑ j : Fin n, (if j < i then centeredMat p A i j else 0)) := by
                  simp_rw [← Finset.sum_add_distrib, ← htri]
              _ = 2 * ∑ e : Edge n, (A e.1.1 e.1.2 - p) := by
                  rw [hgt, hlt]; ring
  rw [hdecomp] at hray
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hn_pos]
  calc (p + (1 - p) / n + 2 / (n : ℝ) ^ 2 * ∑ e : Edge n, (A e.1.1 e.1.2 - p)) * n
      = ((n : ℝ) + ((n : ℝ) ^ 2 - n) * p + 2 * ∑ e : Edge n, (A e.1.1 e.1.2 - p)) / n := by
        field_simp; ring
    _ ≤ (largestEigenvalue A * n) / n := by
        exact div_le_div_of_nonneg_right hray hn_pos.le
    _ = largestEigenvalue A := by field_simp

/-- Upper bound on `λ_max(X) / n` via rank-1 + identity + centered noise matrix. -/
private lemma largest_div_le_of_symm_diag {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hAs : A.IsSymm) (hdiag : ∀ i, A i i = 1) :
    largestEigenvalue A / n ≤
      p + (1 - p) / n + largestEigenvalue (centeredMat p A) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hEs : (centeredMat p A).IsSymm := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [centeredMat]
    · simp [centeredMat, hij, Ne.symm hij, hAs.apply j i]
  obtain ⟨v, hv1, hvmax⟩ := exists_unit_vec_eq_largest hn (isHerm_of_symm hAs)
  have hEray := dotProduct_mulVec_le_largest hn (isHerm_of_symm hEs) v
  rw [hv1, mul_one] at hEray
  have hsplit : ∀ i j : Fin n,
      A i j = p + (if i = j then 1 - p else 0) + centeredMat p A i j := by
    intro i j; by_cases hij : i = j <;> simp [centeredMat, hij, hdiag]
  have hquad : dotProduct v (A *ᵥ v) =
      p * (∑ i : Fin n, v i) ^ 2 + (1 - p) * dotProduct v v +
        dotProduct v (centeredMat p A *ᵥ v) := by
    have h1 : dotProduct v (A *ᵥ v) = ∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm, mul_comm]
    have h2 : dotProduct v (centeredMat p A *ᵥ v) =
        ∑ i : Fin n, ∑ j : Fin n, v i * centeredMat p A i j * v j := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm, mul_comm]
    rw [h1, h2]
    have hsum : ∀ i j : Fin n, v i * A i j * v j =
        p * (v i * v j) + (if i = j then (1 - p) * (v i * v j) else 0) +
          v i * centeredMat p A i j * v j := by
      intro i j
      by_cases hij : i = j
      · simp [centeredMat, hij, hdiag]; ring
      · simp [centeredMat, hij]; ring
    simp_rw [hsum, Finset.sum_add_distrib]
    congr 1; congr 1
    · rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    · simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, dotProduct]
  have hcs : (∑ i : Fin n, v i) ^ 2 ≤ n := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := v)
    have hsumsq : ∑ i : Fin n, (v i) ^ 2 = 1 := by simpa [dotProduct, sq] using hv1
    simpa [hsumsq] using h
  have hbound : largestEigenvalue A ≤ p * n + (1 - p) + largestEigenvalue (centeredMat p A) := by
    rw [← hvmax, hquad, hv1, mul_one]
    nlinarith
  rw [div_le_iff₀ hn_pos]
  calc largestEigenvalue A
      ≤ p * n + (1 - p) + largestEigenvalue (centeredMat p A) := hbound
    _ = (p + (1 - p) / n + largestEigenvalue (centeredMat p A) / n) * n := by
        field_simp

/-- Closed 4-walk combinatorics: if every undirected edge in a 4-cycle has multiplicity ≥ 2,
then `a = c ∨ b = d`. -/
private lemma four_cycle_degenerate {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (h1 : mkEdge a b hab = mkEdge b c hbc ∨ mkEdge a b hab = mkEdge c d hcd ∨
          mkEdge a b hab = mkEdge d a hda)
    (_h2 : mkEdge b c hbc = mkEdge a b hab ∨ mkEdge b c hbc = mkEdge c d hcd ∨
           mkEdge b c hbc = mkEdge d a hda) :
    a = c ∨ b = d := by
  have edge_eq_iff : ∀ {x y u v : Fin n} (hxy : x ≠ y) (huv : u ≠ v),
      mkEdge x y hxy = mkEdge u v huv → (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    intro x y u v hxy huv heq
    have hmin : min x y = min u v := congrArg (fun e => e.1.1) heq
    have hmax : max x y = max u v := congrArg (fun e => e.1.2) heq
    rcases le_total x y with h1 | h1 <;> rcases le_total u v with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2] at hmin
      rw [max_eq_right h1, max_eq_right h2] at hmax
      exact Or.inl ⟨hmin, hmax⟩
    · rw [min_eq_left h1, min_eq_right h2] at hmin
      rw [max_eq_right h1, max_eq_left h2] at hmax
      exact Or.inr ⟨hmin, hmax⟩
    · rw [min_eq_right h1, min_eq_left h2] at hmin
      rw [max_eq_left h1, max_eq_right h2] at hmax
      exact Or.inr ⟨hmax, hmin⟩
    · rw [min_eq_right h1, min_eq_right h2] at hmin
      rw [max_eq_left h1, max_eq_left h2] at hmax
      exact Or.inl ⟨hmax, hmin⟩
  rcases h1 with h1 | h1 | h1
  · rcases edge_eq_iff hab hbc h1 with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact absurd ha hab
    · exact Or.inl ha
  · rcases edge_eq_iff hab hcd h1 with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact Or.inl ha
    · exact absurd ha.symm hda
  · rcases edge_eq_iff hab hda h1 with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact absurd ha.symm hda
    · exact Or.inr hb

/-- Cardinality of degenerate 4-tuples `(a, b, c, d)` with `a = c ∨ b = d` is at most `2 * n ^ 3`. -/
private lemma card_degenerate_four_tuples (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter
      (fun t => t.1 = t.2.2.1 ∨ t.2.1 = t.2.2.2)).card ≤ 2 * n ^ 3 := by
  have hsub : ((Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter
      (fun t => t.1 = t.2.2.1 ∨ t.2.1 = t.2.2.2)) ⊆
      ((Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter (fun t => t.1 = t.2.2.1)) ∪
      ((Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter (fun t => t.2.1 = t.2.2.2)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at ht ⊢
    exact ht
  have hc1 : ((Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter
      (fun t => t.1 = t.2.2.1)).card ≤ n ^ 3 := by
    let S1 : Finset (Fin n × Fin n × Fin n × Fin n) :=
      Finset.univ.filter (fun t => t.1 = t.2.2.1)
    have hcard := Finset.card_le_card_of_injOn (s := S1) (t := Finset.univ)
      (fun t : Fin n × Fin n × Fin n × Fin n => (t.1, t.2.1, t.2.2.2))
      (fun _ _ => Finset.mem_univ _)
      (by
        intro t₁ ht₁ t₂ ht₂ h
        simp only [S1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        simp only [Prod.mk.injEq] at h
        rcases t₁ with ⟨a₁, b₁, c₁, d₁⟩
        rcases t₂ with ⟨a₂, b₂, c₂, d₂⟩
        simp only at ht₁ ht₂ h
        subst ht₁; subst ht₂
        rcases h with ⟨rfl, rfl, rfl⟩
        rfl)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at hcard
    calc S1.card ≤ n * (n * n) := hcard
      _ = n ^ 3 := by ring
  have hc2 : ((Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter
      (fun t => t.2.1 = t.2.2.2)).card ≤ n ^ 3 := by
    let S2 : Finset (Fin n × Fin n × Fin n × Fin n) :=
      Finset.univ.filter (fun t => t.2.1 = t.2.2.2)
    have hcard := Finset.card_le_card_of_injOn (s := S2) (t := Finset.univ)
      (fun t : Fin n × Fin n × Fin n × Fin n => (t.1, t.2.1, t.2.2.1))
      (fun _ _ => Finset.mem_univ _)
      (by
        intro t₁ ht₁ t₂ ht₂ h
        simp only [S2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        simp only [Prod.mk.injEq] at h
        rcases t₁ with ⟨a₁, b₁, c₁, d₁⟩
        rcases t₂ with ⟨a₂, b₂, c₂, d₂⟩
        simp only at ht₁ ht₂ h
        subst ht₁; subst ht₂
        rcases h with ⟨rfl, rfl, rfl⟩
        rfl)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at hcard
    calc S2.card ≤ n * (n * n) := hcard
      _ = n ^ 3 := by ring
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ n ^ 3 + n ^ 3 := Nat.add_le_add hc1 hc2
    _ = 2 * n ^ 3 := by ring

/-- Moments and a.e. bound for a centered Bernoulli(`p`) random variable. -/
private lemma bernoulli_centered_props {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : Set.Icc (0 : ℝ) 1} {Y : Ω → ℝ}
    (hlaw : HasLaw Y (bernoulliMeasure 1 0 p) P) :
    AEMeasurable (fun ω => Y ω - (p : ℝ)) P ∧
    (∀ᵐ ω ∂P, |Y ω - (p : ℝ)| ≤ 1) ∧
    (∫ ω, (Y ω - (p : ℝ)) ∂P = 0) ∧
    (∫ ω, (Y ω - (p : ℝ)) ^ 2 ∂P = (p : ℝ) * (1 - (p : ℝ))) := by
  have hmeasY : AEMeasurable Y P := hlaw.aemeasurable
  have hmeas : AEMeasurable (fun ω => Y ω - (p : ℝ)) P := hmeasY.sub aemeasurable_const
  have hae01 : ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1 := by
    have hm : MeasurableSet ({0, 1} : Set ℝ)ᶜ :=
      ((Set.toFinite ({0, 1} : Set ℝ)).measurableSet).compl
    have hnull : bernoulliMeasure (1 : ℝ) (0 : ℝ) p ({0, 1} : Set ℝ)ᶜ = 0 :=
      bernoulliMeasure_apply_of_notMem_of_notMem p hm (by simp) (by simp)
    rw [← hlaw.map_eq] at hnull
    rw [ae_iff]
    have hset : {ω | ¬(Y ω = 0 ∨ Y ω = 1)} = Y ⁻¹' ({0, 1} : Set ℝ)ᶜ := by
      ext ω; simp
    rw [hset, ← Measure.map_apply_of_aemeasurable hmeasY hm]
    exact hnull
  have hae_bd : ∀ᵐ ω ∂P, |Y ω - (p : ℝ)| ≤ 1 := by
    filter_upwards [hae01] with ω hω
    rcases hω with h | h <;> rw [h, abs_le] <;> constructor <;> linarith [p.2.1, p.2.2]
  have hint_ber : ∀ (f : ℝ → ℝ), Continuous f →
      ∫ ω, f (Y ω) ∂P = (p : ℝ) * f 1 + (1 - (p : ℝ)) * f 0 := by
    intro f hf
    rw [← integral_map hmeasY hf.aestronglyMeasurable, hlaw.map_eq, bernoulliMeasure_def]
    rw [integral_add_measure]
    · simp only [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
        unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    · exact Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.coe_ne_top
    · exact Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.coe_ne_top
  refine ⟨hmeas, hae_bd, ?_, ?_⟩
  · have := hint_ber (fun x => x - (p : ℝ)) (by fun_prop)
    linarith
  · have := hint_ber (fun x => (x - (p : ℝ)) ^ 2) (by fun_prop)
    linarith

/-- If a random variable in an independent family of centered bounded variables appears with
multiplicity exactly 1 in a finite monomial product, the integral of the product is 0. -/
private lemma integral_prod_pow_eq_zero_of_exists_one {Ω ι : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] {ξ : ι → Ω → ℝ}
    (hindep : iIndepFun ξ P)
    (hmeas : ∀ i, AEMeasurable (ξ i) P)
    (hzero : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    (k : ι → ℕ) (i₀ : ι) (hk : k i₀ = 1) :
    ∫ ω, ∏ i : ι, (ξ i ω) ^ (k i) ∂P = 0 := by
  have h := hindep.integral_fun_prod_comp hmeas
    (f := fun i x => x ^ (k i)) (fun i => (continuous_pow (k i)).aestronglyMeasurable)
  rw [h]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  simp [hk, hzero i₀]

/-- Variance bound for the sum of centered off-diagonal entries: `∫ S^2 ≤ n^2`. -/
private lemma integral_sum_sq_le {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : Set.Icc (0 : ℝ) 1} {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSymmetricBernoulli P p X) :
    Integrable (fun ω => (∑ e : Edge n, (X ω e.1.1 e.1.2 - (p : ℝ))) ^ 2) P ∧
    ∫ ω, (∑ e : Edge n, (X ω e.1.1 e.1.2 - (p : ℝ))) ^ 2 ∂P ≤ (n : ℝ) ^ 2 := by
  classical
  let ξ : Edge n → Ω → ℝ := fun e ω => X ω e.1.1 e.1.2 - (p : ℝ)
  have hprops : ∀ e : Edge n,
      AEMeasurable (ξ e) P ∧ (∀ᵐ ω ∂P, |ξ e ω| ≤ 1) ∧ (∫ ω, ξ e ω ∂P = 0) ∧
      (∫ ω, (ξ e ω) ^ 2 ∂P = (p : ℝ) * (1 - (p : ℝ))) :=
    fun e => bernoulli_centered_props (hX.law e.1.1 e.1.2 e.2)
  have hmeas : ∀ e, AEMeasurable (ξ e) P := fun e => (hprops e).1
  have hbd : ∀ e, ∀ᵐ ω ∂P, |ξ e ω| ≤ 1 := fun e => (hprops e).2.1
  have hzero : ∀ e, ∫ ω, ξ e ω ∂P = 0 := fun e => (hprops e).2.2.1
  have hindep : iIndepFun ξ P :=
    hX.indep.comp (fun _ x => x - (p : ℝ)) (fun _ => measurable_id.sub measurable_const)
  have hint_prod : ∀ e₁ e₂ : Edge n, Integrable (fun ω => ξ e₁ ω * ξ e₂ ω) P := by
    intro e₁ e₂
    refine Integrable.of_bound ((hmeas e₁).mul (hmeas e₂)).aestronglyMeasurable 1 ?_
    filter_upwards [hbd e₁, hbd e₂] with ω h1 h2
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ h1 (abs_nonneg _) h2
  have hsq_eq : (fun ω => (∑ e : Edge n, ξ e ω) ^ 2) =
      (fun ω => ∑ e₁ : Edge n, ∑ e₂ : Edge n, ξ e₁ ω * ξ e₂ ω) := by
    ext ω; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hint_sq : Integrable (fun ω => (∑ e : Edge n, ξ e ω) ^ 2) P := by
    rw [hsq_eq]
    exact integrable_finsetSum _ fun e₁ _ => integrable_finsetSum _ fun e₂ _ => hint_prod e₁ e₂
  refine ⟨hint_sq, ?_⟩
  rw [hsq_eq, integral_finsetSum _ fun e₁ _ => integrable_finsetSum _ fun e₂ _ => hint_prod e₁ e₂]
  have hterm : ∀ e₁ e₂ : Edge n,
      ∫ ω, ξ e₁ ω * ξ e₂ ω ∂P = if e₁ = e₂ then (p : ℝ) * (1 - (p : ℝ)) else 0 := by
    intro e₁ e₂
    by_cases h : e₁ = e₂
    · subst h; simp only [ite_true, ← sq]; exact (hprops e₁).2.2.2
    · simp only [if_neg h]
      let k : Edge n → ℕ := fun e => (if e = e₁ then 1 else 0) + (if e = e₂ then 1 else 0)
      have hprod_eq : (fun ω => ξ e₁ ω * ξ e₂ ω) = (fun ω => ∏ e : Edge n, (ξ e ω) ^ (k e)) := by
        ext ω
        have hsub : ∀ e : Edge n, e ∉ ({e₁, e₂} : Finset (Edge n)) → (ξ e ω) ^ (k e) = 1 := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
          simp [k, he.1, he.2]
        rw [← Finset.prod_subset (Finset.subset_univ ({e₁, e₂} : Finset (Edge n)))
          (fun e _ he => hsub e he)]
        rw [Finset.prod_pair h]
        simp [k, h, Ne.symm h]
      rw [hprod_eq]
      exact integral_prod_pow_eq_zero_of_exists_one hindep hmeas hzero k e₁ (by simp [k, h])
  simp_rw [integral_finsetSum _ fun e₂ _ => hint_prod _ e₂, hterm, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hp_le : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 := by nlinarith [p.2.1, p.2.2]
  have hcard : (Fintype.card (Edge n) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : Fintype.card (Edge n) ≤ Fintype.card (Fin n × Fin n) := Fintype.card_subtype_le _
    have h2 : Fintype.card (Fin n × Fin n) = n ^ 2 := by simp [pow_two]
    exact_mod_cast h2 ▸ h1
  calc (Fintype.card (Edge n) : ℝ) * ((p : ℝ) * (1 - (p : ℝ)))
      ≤ (Fintype.card (Edge n) : ℝ) * 1 := mul_le_mul_of_nonneg_left hp_le (Nat.cast_nonneg _)
    _ = (Fintype.card (Edge n) : ℝ) := mul_one _
    _ ≤ (n : ℝ) ^ 2 := hcard

/-- Fourth moment bound: `∫ trace (E^4) ≤ 2 * n^3`. -/
private lemma integral_trace_pow_four_le {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : Set.Icc (0 : ℝ) 1} {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSymmetricBernoulli P p X) :
    Integrable (fun ω => ((centeredMat (p : ℝ) (X ω)) ^ 4).trace) P ∧
    ∫ ω, ((centeredMat (p : ℝ) (X ω)) ^ 4).trace ∂P ≤ 2 * (n : ℝ) ^ 3 := by
  classical
  let ξ : Edge n → Ω → ℝ := fun e ω => X ω e.1.1 e.1.2 - (p : ℝ)
  have hprops : ∀ e : Edge n,
      AEMeasurable (ξ e) P ∧ (∀ᵐ ω ∂P, |ξ e ω| ≤ 1) ∧ (∫ ω, ξ e ω ∂P = 0) :=
    fun e =>
      let hp := bernoulli_centered_props (hX.law e.1.1 e.1.2 e.2)
      ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hmeas : ∀ e, AEMeasurable (ξ e) P := fun e => (hprops e).1
  have hbd : ∀ e, ∀ᵐ ω ∂P, |ξ e ω| ≤ 1 := fun e => (hprops e).2.1
  have hzero : ∀ e, ∫ ω, ξ e ω ∂P = 0 := fun e => (hprops e).2.2
  have hindep : iIndepFun ξ P :=
    hX.indep.comp (fun _ x => x - (p : ℝ)) (fun _ => measurable_id.sub measurable_const)
  have hentry : ∀ (ω : Ω) (i j : Fin n),
      centeredMat (p : ℝ) (X ω) i j = if h : i = j then 0 else ξ (mkEdge i j h) ω := by
    intro ω i j
    by_cases h : i = j
    · simp [centeredMat, h]
    · simp only [centeredMat, h, ite_false, dite_false, ξ, mkEdge]
      rcases lt_or_gt_of_ne h with hlt | hgt
      · simp [min_eq_left hlt.le, max_eq_right hlt.le]
      · simp [min_eq_right hgt.le, max_eq_left hgt.le, (hX.symm ω).apply i j]
  let term : (Fin n × Fin n × Fin n × Fin n) → Ω → ℝ := fun t ω =>
    centeredMat (p : ℝ) (X ω) t.1 t.2.1 *
    centeredMat (p : ℝ) (X ω) t.2.1 t.2.2.1 *
    centeredMat (p : ℝ) (X ω) t.2.2.1 t.2.2.2 *
    centeredMat (p : ℝ) (X ω) t.2.2.2 t.1
  have htrace_eq : ∀ ω, ((centeredMat (p : ℝ) (X ω)) ^ 4).trace =
      ∑ t : Fin n × Fin n × Fin n × Fin n, term t ω := by
    intro ω
    let E := centeredMat (p : ℝ) (X ω)
    change (E ^ 4).trace = ∑ t : Fin n × Fin n × Fin n × Fin n,
      E t.1 t.2.1 * E t.2.1 t.2.2.1 * E t.2.2.1 t.2.2.2 * E t.2.2.2 t.1
    simp only [Matrix.trace, Matrix.diag, pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ d : Fin n, (∑ c : Fin n, (∑ b : Fin n, E a b * E b c) * E c d) * E d a
        = ∑ d : Fin n, ∑ c : Fin n, ∑ b : Fin n, E a b * E b c * E c d * E d a := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ c : Fin n, ∑ d : Fin n, ∑ b : Fin n, E a b * E b c * E c d * E d a :=
          Finset.sum_comm
      _ = ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n, E a b * E b c * E c d * E d a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, E a b * E b c * E c d * E d a :=
          Finset.sum_comm
  have hterm_meas : ∀ t, AEMeasurable (term t) P := by
    intro ⟨a, b, c, d⟩
    have hm : ∀ i j : Fin n, AEMeasurable (fun ω => centeredMat (p : ℝ) (X ω) i j) P := by
      intro i j
      simp_rw [hentry _ i j]
      by_cases h : i = j
      · simp [h, aemeasurable_const]
      · simp [h, hmeas]
    exact (((hm a b).mul (hm b c)).mul (hm c d)).mul (hm d a)
  have hterm_bd : ∀ t, ∀ᵐ ω ∂P, |term t ω| ≤ 1 := by
    intro ⟨a, b, c, d⟩
    have hb : ∀ i j : Fin n, ∀ᵐ ω ∂P, |centeredMat (p : ℝ) (X ω) i j| ≤ 1 := by
      intro i j
      simp_rw [hentry _ i j]
      by_cases h : i = j
      · simp [h]
      · simp only [h, dite_false]; exact hbd (mkEdge i j h)
    filter_upwards [hb a b, hb b c, hb c d, hb d a] with ω h1 h2 h3 h4
    simp only [term, abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ h1 (abs_nonneg _) h2) (abs_nonneg _) h3)
      (abs_nonneg _) h4
  have hterm_int : ∀ t, Integrable (term t) P := fun t =>
    Integrable.of_bound (hterm_meas t).aestronglyMeasurable 1 (by
      filter_upwards [hterm_bd t] with ω hω; simpa [Real.norm_eq_abs] using hω)
  have htrace_int : Integrable (fun ω => ((centeredMat (p : ℝ) (X ω)) ^ 4).trace) P := by
    simp_rw [htrace_eq]
    exact integrable_finsetSum _ fun t _ => hterm_int t
  refine ⟨htrace_int, ?_⟩
  simp_rw [htrace_eq]
  rw [integral_finsetSum _ fun t _ => hterm_int t]
  have hvanish : ∀ (e₀ e₁ e₂ e₃ : Edge n), e₀ ≠ e₁ → e₀ ≠ e₂ → e₀ ≠ e₃ →
      ∫ ω, ξ e₀ ω * ξ e₁ ω * ξ e₂ ω * ξ e₃ ω ∂P = 0 := by
    intro e₀ e₁ e₂ e₃ h01 h02 h03
    let k : Edge n → ℕ := fun e =>
      (if e = e₀ then 1 else 0) + (if e = e₁ then 1 else 0) +
      (if e = e₂ then 1 else 0) + (if e = e₃ then 1 else 0)
    have hprod_eq : (fun ω => ξ e₀ ω * ξ e₁ ω * ξ e₂ ω * ξ e₃ ω) =
        (fun ω => ∏ e : Edge n, (ξ e ω) ^ (k e)) := by
      ext ω
      let S : Finset (Edge n) := {e₀, e₁, e₂, e₃}
      have hsub : ∀ e : Edge n, e ∉ S → (ξ e ω) ^ (k e) = 1 := by
        intro e he
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at he
        simp [k, he.1, he.2.1, he.2.2.1, he.2.2.2]
      rw [← Finset.prod_subset (Finset.subset_univ S) (fun e _ he => hsub e he)]
      have hsum_k : ∏ e ∈ S, (ξ e ω) ^ (k e) =
          (ξ e₀ ω) ^ (1 : ℕ) * (ξ e₁ ω) ^ (1 : ℕ) * (ξ e₂ ω) ^ (1 : ℕ) * (ξ e₃ ω) ^ (1 : ℕ) := by
        rw [show S = insert e₀ {e₁, e₂, e₃} from rfl,
          Finset.prod_insert (by simp [h01, h02, h03])]
        have hk0 : k e₀ = 1 := by simp [k, h01, h02, h03]
        rw [hk0]
        have htail : ∏ e ∈ ({e₁, e₂, e₃} : Finset (Edge n)), (ξ e ω) ^ (k e) =
            ξ e₁ ω * ξ e₂ ω * ξ e₃ ω := by
          have hk' : ∀ e ∈ ({e₁, e₂, e₃} : Finset (Edge n)),
              k e = (if e = e₁ then 1 else 0) + (if e = e₂ then 1 else 0) +
                (if e = e₃ then 1 else 0) := by
            intro e he
            have hne : e ≠ e₀ := by
              intro rfl; simp [h01, h02, h03] at he
            simp [k, hne]
          rw [Finset.prod_congr rfl fun e he => by rw [hk' e he]]
          by_cases h12 : e₁ = e₂
          · subst h12
            by_cases h13 : e₁ = e₃
            · subst h13; simp; ring
            · rw [show ({e₁, e₁, e₃} : Finset (Edge n)) = {e₁, e₃} by ext x; simp]
              rw [Finset.prod_pair h13]
              simp only [h13, Ne.symm h13, ite_true, ite_false]
              ring
          · by_cases h13 : e₁ = e₃
            · subst h13
              rw [show ({e₁, e₂, e₁} : Finset (Edge n)) = {e₁, e₂} by ext x; simp; tauto]
              rw [Finset.prod_pair h12]
              simp only [h12, Ne.symm h12, ite_true, ite_false]
              ring
            · by_cases h23 : e₂ = e₃
              · subst h23
                rw [show ({e₁, e₂, e₂} : Finset (Edge n)) = {e₁, e₂} by ext x; simp]
                rw [Finset.prod_pair h12]
                simp only [h12, Ne.symm h12, ite_true, ite_false]
                ring
              · rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23]
                simp only [h12, h13, h23, Ne.symm h12, Ne.symm h13, Ne.symm h23, ite_true, ite_false]
                ring
        rw [htail]; ring
      exact (by simpa using hsum_k : ∏ e ∈ S, (ξ e ω) ^ (k e) = _).symm
    rw [hprod_eq]
    exact integral_prod_pow_eq_zero_of_exists_one hindep hmeas hzero k e₀
      (by simp [k, h01, h02, h03])
  let D : Finset (Fin n × Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun t => t.1 = t.2.2.1 ∨ t.2.1 = t.2.2.2)
  have hterm_le : ∀ t : Fin n × Fin n × Fin n × Fin n,
      ∫ ω, term t ω ∂P ≤ if t ∈ D then (1 : ℝ) else 0 := by
    intro ⟨a, b, c, d⟩
    by_cases hmem : (a, b, c, d) ∈ D
    · simp only [if_pos hmem]
      calc ∫ ω, term (a, b, c, d) ω ∂P
          ≤ ∫ ω, (1 : ℝ) ∂P := by
            refine integral_mono_ae (hterm_int _) (integrable_const 1) ?_
            filter_upwards [hterm_bd (a, b, c, d)] with ω hω
            exact (le_abs_self _).trans hω
        _ = 1 := by simp
    · simp only [if_neg hmem]
      have hne : ¬(a = c ∨ b = d) := by
        simpa [D] using hmem
      by_cases hab : a = b
      · simp [term, hentry, hab]
      by_cases hbc : b = c
      · simp [term, hentry, hbc]
      by_cases hcd : c = d
      · simp [term, hentry, hcd]
      by_cases hda : d = a
      · simp [term, hentry, hda]
      have hfn : term (a, b, c, d) = fun ω =>
          ξ (mkEdge a b hab) ω * ξ (mkEdge b c hbc) ω *
          ξ (mkEdge c d hcd) ω * ξ (mkEdge d a hda) ω := by
        ext ω; simp [term, hentry, hab, hbc, hcd, hda]
      rw [hfn]
      set e1 := mkEdge a b hab
      set e2 := mkEdge b c hbc
      set e3 := mkEdge c d hcd
      set e4 := mkEdge d a hda
      by_cases h1 : e1 ≠ e2 ∧ e1 ≠ e3 ∧ e1 ≠ e4
      · rw [hvanish e1 e2 e3 e4 h1.1 h1.2.1 h1.2.2]
      by_cases h2 : e2 ≠ e1 ∧ e2 ≠ e3 ∧ e2 ≠ e4
      · have hcomm : (fun ω => ξ e1 ω * ξ e2 ω * ξ e3 ω * ξ e4 ω) =
            (fun ω => ξ e2 ω * ξ e1 ω * ξ e3 ω * ξ e4 ω) := by ext ω; ring
        rw [hcomm, hvanish e2 e1 e3 e4 h2.1 h2.2.1 h2.2.2]
      · exfalso
        push Not at h1 h2
        have h1' : e1 = e2 ∨ e1 = e3 ∨ e1 = e4 := by tauto
        have h2' : e2 = e1 ∨ e2 = e3 ∨ e2 = e4 := by tauto
        exact hne (four_cycle_degenerate hab hbc hcd hda h1' h2')
  calc ∑ t : Fin n × Fin n × Fin n × Fin n, ∫ ω, term t ω ∂P
      ≤ ∑ t : Fin n × Fin n × Fin n × Fin n, (if t ∈ D then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun t _ => hterm_le t
    _ = (D.card : ℝ) := by simp [Finset.sum_ite_mem]
    _ ≤ (2 * n ^ 3 : ℕ) := Nat.cast_le.mpr (card_degenerate_four_tuples n)
    _ = 2 * (n : ℝ) ^ 3 := by push_cast; ring

/-- Main theorem proof. -/
private theorem main_proof : ∀ (p : Set.Icc (0 : ℝ) 1)
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ),
    (∀ n, IsSymmetricBernoulli (P n) p (X n)) →
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => P n {ω | ε ≤ |largestEigenvalue (X n ω) / n - (p : ℝ)|})
        atTop (𝓝 0) := by
  intro p Ω _ P _ X hX ε hε
  let g : ℕ → ENNReal := fun n =>
    ENNReal.ofReal (4 / (ε ^ 2 * (n : ℝ) ^ 2) + 32 / (ε ^ 4 * (n : ℝ)))
  have hg_real : Tendsto (fun n : ℕ => 4 / (ε ^ 2 * (n : ℝ) ^ 2) + 32 / (ε ^ 4 * (n : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 4 / (ε ^ 2 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ => (ε ^ 2) * (n : ℝ) ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity)
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.div_atTop ht
    have h2 : Tendsto (fun n : ℕ => 32 / (ε ^ 4 * (n : ℝ))) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ => (ε ^ 4) * (n : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop ht
    simpa using h1.add h2
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuous_ofReal.continuousAt.tendsto).comp hg_real
    rw [ENNReal.ofReal_zero] at hcomp
    exact hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tendsto
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop (max 1 ⌈2 / ε⌉₊)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn_eps : 2 / ε ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
  have h1p_div : (1 - (p : ℝ)) / n ≤ ε / 2 := by
    rw [div_le_iff₀ hnR_pos]
    have h2 : 2 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn_eps
    linarith [p.2.1]
  let S : Ω n → ℝ := fun ω => ∑ e : Edge n, (X n ω e.1.1 e.1.2 - (p : ℝ))
  let T : Ω n → ℝ := fun ω => ((centeredMat (p : ℝ) (X n ω)) ^ 4).trace
  let A_low : Set (Ω n) := {ω | (ε * (n : ℝ) ^ 2 / 2) ^ 2 ≤ (S ω) ^ 2}
  let A_hi : Set (Ω n) := {ω | ((ε / 2) * (n : ℝ)) ^ 4 ≤ T ω}
  have hsub : {ω | ε ≤ |largestEigenvalue (X n ω) / n - (p : ℝ)|} ⊆ A_low ∪ A_hi := by
    intro ω hω
    change ε ≤ |largestEigenvalue (X n ω) / n - (p : ℝ)| at hω
    rcases le_abs.mp hω with hpos | hneg
    · right
      have hup := largest_div_le_of_symm_diag hn_pos p.2.1 p.2.2 ((hX n).symm ω) ((hX n).diag ω)
      have hE_ge : (ε / 2) * (n : ℝ) ≤ largestEigenvalue (centeredMat (p : ℝ) (X n ω)) := by
        have h1 : ε / 2 ≤ largestEigenvalue (centeredMat (p : ℝ) (X n ω)) / n := by linarith
        exact (le_div_iff₀ hnR_pos).mp h1
      have hEs : (centeredMat (p : ℝ) (X n ω)).IsSymm := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [centeredMat]
        · simp [centeredMat, hij, Ne.symm hij, ((hX n).symm ω).apply j i]
      calc ((ε / 2) * (n : ℝ)) ^ 4
          ≤ (largestEigenvalue (centeredMat (p : ℝ) (X n ω))) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hE_ge 4
        _ ≤ T ω := largest_pow_four_le_trace_pow_four hn_pos (isHerm_of_symm hEs)
    · left
      have hlo := largest_div_ge_of_symm_diag hn_pos ((hX n).symm ω) ((hX n).diag ω) (p : ℝ)
      have h1p_nn : 0 ≤ (1 - (p : ℝ)) / n := div_nonneg (by linarith [p.2.2]) hnR_pos.le
      have hS_le : (2 / (n : ℝ) ^ 2) * S ω ≤ -ε := by linarith
      have hS_abs : ε * (n : ℝ) ^ 2 / 2 ≤ -S ω := by
        have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
        have h := mul_le_mul_of_nonneg_left hS_le hn2.le
        have : (n : ℝ) ^ 2 * (2 / (n : ℝ) ^ 2 * S ω) = 2 * S ω := by field_simp
        linarith
      calc (ε * (n : ℝ) ^ 2 / 2) ^ 2
          ≤ (-S ω) ^ 2 := pow_le_pow_left₀ (by positivity) hS_abs 2
        _ = (S ω) ^ 2 := neg_sq _
  have hS_int := integral_sum_sq_le (hX n)
  have hT_int := integral_trace_pow_four_le (hX n)
  have hP_low : P n A_low ≤ ENNReal.ofReal (4 / (ε ^ 2 * (n : ℝ) ^ 2)) := by
    have hc_pos : 0 < (ε * (n : ℝ) ^ 2 / 2) ^ 2 := by positivity
    have hm := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => sq_nonneg (S ω)) hS_int.1 ((ε * (n : ℝ) ^ 2 / 2) ^ 2)
    have hreal : (P n).real A_low ≤ (∫ ω, (S ω) ^ 2 ∂P n) / (ε * (n : ℝ) ^ 2 / 2) ^ 2 :=
      (le_div_iff₀' hc_pos).mpr hm
    calc P n A_low
        = ENNReal.ofReal ((P n).real A_low) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal ((∫ ω, (S ω) ^ 2 ∂P n) / (ε * (n : ℝ) ^ 2 / 2) ^ 2) :=
          ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ 2 / (ε * (n : ℝ) ^ 2 / 2) ^ 2) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hS_int.2 hc_pos.le)
      _ = ENNReal.ofReal (4 / (ε ^ 2 * (n : ℝ) ^ 2)) := by
          congr 1; field_simp; ring
  have hP_hi : P n A_hi ≤ ENNReal.ofReal (32 / (ε ^ 4 * (n : ℝ))) := by
    have hc_pos : 0 < ((ε / 2) * (n : ℝ)) ^ 4 := by positivity
    have hT_nn : 0 ≤ᵐ[P n] T := Eventually.of_forall fun ω => by
      have hEs : (centeredMat (p : ℝ) (X n ω)).IsSymm := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [centeredMat]
        · simp [centeredMat, hij, Ne.symm hij, ((hX n).symm ω).apply j i]
      exact trace_pow_four_nonneg (isHerm_of_symm hEs)
    have hm := mul_meas_ge_le_integral_of_nonneg hT_nn hT_int.1 (((ε / 2) * (n : ℝ)) ^ 4)
    have hreal : (P n).real A_hi ≤ (∫ ω, T ω ∂P n) / ((ε / 2) * (n : ℝ)) ^ 4 :=
      (le_div_iff₀' hc_pos).mpr hm
    calc P n A_hi
        = ENNReal.ofReal ((P n).real A_hi) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal ((∫ ω, T ω ∂P n) / ((ε / 2) * (n : ℝ)) ^ 4) :=
          ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal ((2 * (n : ℝ) ^ 3) / ((ε / 2) * (n : ℝ)) ^ 4) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hT_int.2 hc_pos.le)
      _ = ENNReal.ofReal (32 / (ε ^ 4 * (n : ℝ))) := by
          congr 1; field_simp; ring
  calc P n {ω | ε ≤ |largestEigenvalue (X n ω) / n - (p : ℝ)|}
      ≤ P n (A_low ∪ A_hi) := measure_mono hsub
    _ ≤ P n A_low + P n A_hi := measure_union_le _ _
    _ ≤ ENNReal.ofReal (4 / (ε ^ 2 * (n : ℝ) ^ 2)) + ENNReal.ofReal (32 / (ε ^ 4 * (n : ℝ))) :=
        add_le_add hP_low hP_hi
    _ = g n := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end OMA.P_mo_290828_c2

theorem OMA.solution : type_of% @OMA.S_mo_290828_c2.main :=
  OMA.P_mo_290828_c2.main_proof
