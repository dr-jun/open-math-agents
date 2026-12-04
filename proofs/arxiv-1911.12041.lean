import OMAStatements.S_arxiv_1911_12041

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041.main := by
  intro H K _ _ _ _ _ _ A T γ hγ hγA hT ⟨w₀, hw₀⟩
  refine ⟨⟨w₀, by simp [hw₀]⟩, fun x w hw => ?_⟩
  have hAw : A.adjoint (A w - T (A w)) = 0 :=
    (smul_eq_zero.mp (sub_eq_self.mp hw)).resolve_left hγ.ne'
  have hTaw : T (A w) = A w := by
    have hcut := hT.2 (A w) (A w₀) hw₀
    have horth : ⟪T (A w) - A w, A (w - w₀)⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← neg_sub (A w), map_neg, hAw, neg_zero,
        inner_zero_left]
    rw [show T (A w) - A w₀ = (T (A w) - A w) + A (w - w₀) by rw [map_sub]; abel,
      inner_add_right, horth, add_zero, real_inner_self_eq_norm_sq] at hcut
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcut (sq_nonneg _))))
  set d : K := A x - T (A x)
  have hd_le : ‖d‖ ^ 2 ≤ ⟪A.adjoint d, x - w⟫_ℝ := by
    have h := hT.2 (A x) (A w) hTaw
    rw [show T (A x) - A x = -d by simp [d], inner_neg_left] at h
    rw [ContinuousLinearMap.adjoint_inner_left, map_sub,
      show A x - A w = d + (T (A x) - A w) by simp [d],
      inner_add_right, real_inner_self_eq_norm_sq]
    linarith
  have hadj : ‖A.adjoint d‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖d‖ ^ 2 := by
    have h1 : ‖A.adjoint d‖ ≤ ‖A‖ * ‖d‖ := by
      simpa [LinearIsometryEquiv.norm_map] using A.adjoint.le_opNorm d
    nlinarith [norm_nonneg (A.adjoint d), norm_nonneg A, norm_nonneg d]
  have hA2 : 0 < ‖A‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) fun h => by
    rw [← h, div_zero] at hγA; linarith
  have hγA2 : γ * ‖A‖ ^ 2 < 1 := (lt_div_iff₀ hA2).mp hγA
  have hstep : ⟪(x - γ • A.adjoint d) - x, (x - γ • A.adjoint d) - w⟫_ℝ =
      -γ * ⟪A.adjoint d, x - w⟫_ℝ + γ ^ 2 * ‖A.adjoint d‖ ^ 2 := by
    rw [show (x - γ • A.adjoint d) - x = -(γ • A.adjoint d) by abel,
      show (x - γ • A.adjoint d) - w = (x - w) - γ • A.adjoint d by abel,
      inner_neg_left, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]; ring
  rw [hstep]
  have h1 : γ ^ 2 * ‖A.adjoint d‖ ^ 2 ≤ γ ^ 2 * (‖A‖ ^ 2 * ‖d‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hadj (sq_nonneg γ)
  have h2 : γ ^ 2 * (‖A‖ ^ 2 * ‖d‖ ^ 2) ≤ γ * ‖d‖ ^ 2 := by
    have : γ ^ 2 * ‖A‖ ^ 2 ≤ γ := by nlinarith
    nlinarith [sq_nonneg ‖d‖]
  nlinarith
