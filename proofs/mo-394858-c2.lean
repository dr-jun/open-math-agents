import OMAStatements.S_mo_394858_c2

namespace OMA.P_mo_394858_c2

private def linearForms {n : ℕ} (a : Fin n → ℝ) : Fin (n + 1) → Fin (n + 1) → ℂ :=
  Fin.cons (Fin.cons 1 0) fun i => Fin.cons (a i : ℂ) fun j => if i = j then -1 else 0

private lemma linearForms_linearIndependent {n : ℕ} (a : Fin n → ℝ) :
    LinearIndependent ℂ (linearForms a) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsucc : ∀ j : Fin n, c j.succ = 0 := by
    intro j
    have h := congr_fun hc j.succ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_succ, linearForms, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add,
      mul_ite, mul_neg, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      neg_eq_zero] at h
    exact h
  have hzero : c 0 = 0 := by
    have h := congr_fun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_succ, hsucc, zero_mul, Finset.sum_const_zero, add_zero,
      linearForms, Fin.cons_zero, mul_one] at h
    exact h
  intro k
  refine Fin.cases ?_ ?_ k
  · exact hzero
  · exact hsucc

private lemma isAlgebraic_ofReal_complex {r : ℝ} (hr : IsAlgebraic ℚ r) :
    IsAlgebraic ℚ (r : ℂ) := by
  let φ : ℝ →ₐ[ℚ] ℂ :=
    { Complex.ofRealHom with
      commutes' := fun q => by simp }
  obtain ⟨p, hp0, hp⟩ := hr
  refine ⟨p, hp0, ?_⟩
  change Polynomial.aeval (φ r) p = 0
  rw [Polynomial.aeval_algHom_apply φ r p, hp, map_zero]

private lemma linearForms_isAlgebraic {n : ℕ} {a : Fin n → ℝ}
    (hAlg : ∀ i, IsAlgebraic ℚ (a i)) :
    ∀ i j, IsAlgebraic ℚ (linearForms a i j) := by
  intro i j
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ j
    · simpa [linearForms] using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) 1)
    · intro j'
      simpa [linearForms] using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) 0)
  · intro i'
    refine Fin.cases ?_ ?_ j
    · simpa [linearForms] using isAlgebraic_ofReal_complex (hAlg i')
    · intro j'
      simp only [linearForms, Fin.cons_succ]
      split_ifs
      · simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1))
      · simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) 0)

private lemma prod_linearForms_norm {n : ℕ} (a : Fin n → ℝ) (q : ℕ) (hq : 0 < q) (p : Fin n → ℤ) :
    ‖∏ k, ∑ j, linearForms a k j * (((Fin.cons (q : ℤ) p : Fin (n + 1) → ℤ) j : ℤ) : ℂ)‖ =
      (q : ℝ) * ∏ i : Fin n, ((q : ℝ) * |a i - (p i : ℝ) / (q : ℝ)|) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [norm_prod, Fin.prod_univ_succ]
  congr 1
  · simp [linearForms, Fin.sum_univ_succ]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hsum :
        ∑ j : Fin (n + 1), linearForms a i.succ j *
            (((Fin.cons (q : ℤ) p : Fin (n + 1) → ℤ) j : ℤ) : ℂ) =
          (q : ℂ) * ((a i : ℂ) - (p i : ℂ) / (q : ℂ)) := by
      rw [Fin.sum_univ_succ]
      simp only [linearForms, Fin.cons_zero, Fin.cons_succ, Int.cast_natCast,
        ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      field_simp [hqC]
      ring
    rw [hsum, norm_mul, Complex.norm_natCast]
    congr 1
    rw [show (a i : ℂ) - (p i : ℂ) / (q : ℂ) = ((a i - (p i : ℝ) / (q : ℝ) : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.norm_real _

private lemma bound_on_proper_subspace {n : ℕ} (a : Fin n → ℝ)
    (hIndep : LinearIndependent ℚ (Fin.cons 1 a : Fin (n + 1) → ℝ))
    (T : Submodule ℚ (Fin (n + 1) → ℚ)) (hT : T ≠ ⊤) :
    ∃ Q_T : ℕ, ∀ (q : ℕ) (p : Fin n → ℤ), 0 < q →
      (∀ i, |a i - (p i : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ)) →
      (fun j => (((Fin.cons (q : ℤ) p : Fin (n + 1) → ℤ) j : ℤ) : ℚ)) ∈ T →
      q ≤ Q_T := by
  have ⟨v, hv⟩ : ∃ v, v ∉ T := by
    by_contra h
    push Not at h
    exact hT (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨U, hTU⟩ := T.exists_isCompl
  let π : (Fin (n + 1) → ℚ) →ₗ[ℚ] U := Submodule.projectionOnto U T hTU.symm
  have hπT : ∀ x ∈ T, π x = 0 := fun x hx =>
    Submodule.projectionOnto_apply_right hTU.symm ⟨x, hx⟩
  have hπv : (π v : Fin (n + 1) → ℚ) ≠ 0 := by
    intro h0
    apply hv
    have hmem : v ∈ T ⊔ U := hTU.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨t, ht, u, hu, htu⟩ := Submodule.mem_sup.mp hmem
    have hπu : π u = ⟨u, hu⟩ := Submodule.projectionOnto_apply_left hTU.symm ⟨u, hu⟩
    have hu0 : u = 0 := by
      have : π v = ⟨u, hu⟩ := by rw [← htu, map_add, hπT t ht, zero_add, hπu]
      have : (π v : Fin (n + 1) → ℚ) = u := congr_arg Subtype.val this
      exact this.symm.trans h0
    rwa [← htu, hu0, add_zero]
  have ⟨k0, hk0⟩ : ∃ k : Fin (n + 1), (π v : Fin (n + 1) → ℚ) k ≠ 0 := by
    by_contra h
    push Not at h
    exact hπv (funext h)
  let φ : (Fin (n + 1) → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj k0).comp (U.subtype.comp π)
  have hφT : ∀ x ∈ T, φ x = 0 := fun x hx => by
    simp [φ, hπT x hx]
  have hφv : φ v ≠ 0 := by
    simpa [φ] using hk0
  let c : Fin (n + 1) → ℚ := fun j => φ (Pi.single j 1)
  have hc_eval : ∀ x : Fin (n + 1) → ℚ, φ x = ∑ j, c j * x j := by
    intro x
    have hx : x = ∑ j : Fin (n + 1), x j • Pi.single j (1 : ℚ) := by
      ext k
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hφv
    rw [hc_eval v, hc0]
    simp
  let α : ℝ := ∑ j : Fin (n + 1), (c j : ℝ) * (Fin.cons 1 a : Fin (n + 1) → ℝ) j
  have hα_ne : α ≠ 0 := by
    intro hα0
    apply hc_ne
    have hsum0 : ∑ j : Fin (n + 1), c j • (Fin.cons 1 a : Fin (n + 1) → ℝ) j = 0 := by
      simpa only [Rat.smul_def] using hα0
    exact funext (Fintype.linearIndependent_iff.mp hIndep c hsum0)
  have hα_pos : 0 < |α| := abs_pos.mpr hα_ne
  refine ⟨⌈(∑ i : Fin n, |(c i.succ : ℝ)|) / |α|⌉₊, ?_⟩
  intro q p hq happrox hxT
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hφx : φ (fun j => (((Fin.cons (q : ℤ) p : Fin (n + 1) → ℤ) j : ℤ) : ℚ)) = 0 :=
    hφT _ hxT
  rw [hc_eval] at hφx
  have hlinR : (c 0 : ℝ) * (q : ℝ) + ∑ i : Fin n, (c i.succ : ℝ) * (p i : ℝ) = 0 := by
    have h := congr_arg (fun z : ℚ => (z : ℝ)) hφx
    push_cast at h
    rw [Fin.sum_univ_succ] at h
    simpa only [Fin.cons_zero, Fin.cons_succ, Int.cast_natCast] using h
  have hlinDiv : (c 0 : ℝ) + ∑ i : Fin n, (c i.succ : ℝ) * ((p i : ℝ) / (q : ℝ)) = 0 := by
    have h := congr_arg (fun t : ℝ => t / (q : ℝ)) hlinR
    simp only [zero_div, add_div, Finset.sum_div, mul_div_cancel_right₀ _ hq_ne, mul_div_assoc] at h
    exact h
  have hα_eq : α = ∑ i : Fin n, (c i.succ : ℝ) * (a i - (p i : ℝ) / (q : ℝ)) := by
    have hα_split : α = (c 0 : ℝ) + ∑ i : Fin n, (c i.succ : ℝ) * a i := by
      simp only [α, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_one]
    have hsub := congr_arg (fun t => α - t) hlinDiv
    simp only [sub_zero] at hsub
    rw [← hsub, hα_split]
    have : (c 0 : ℝ) + ∑ i : Fin n, (c i.succ : ℝ) * a i -
        ((c 0 : ℝ) + ∑ i : Fin n, (c i.succ : ℝ) * ((p i : ℝ) / (q : ℝ))) =
        ∑ i : Fin n, ((c i.succ : ℝ) * a i - (c i.succ : ℝ) * ((p i : ℝ) / (q : ℝ))) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hα_le : |α| ≤ (∑ i : Fin n, |(c i.succ : ℝ)|) / (q : ℝ) := by
    rw [hα_eq, Finset.sum_div]
    calc
      |∑ i : Fin n, (c i.succ : ℝ) * (a i - (p i : ℝ) / (q : ℝ))|
          ≤ ∑ i : Fin n, |(c i.succ : ℝ) * (a i - (p i : ℝ) / (q : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |(c i.succ : ℝ)| * |a i - (p i : ℝ) / (q : ℝ)| := by
            refine Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i : Fin n, |(c i.succ : ℝ)| * (1 / (q : ℝ)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (happrox i) (abs_nonneg _)
      _ = ∑ i : Fin n, |(c i.succ : ℝ)| / (q : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => mul_one_div _ _
  have hq_leR : (q : ℝ) ≤ (∑ i : Fin n, |(c i.succ : ℝ)|) / |α| := by
    rw [le_div_iff₀ hα_pos]
    have := mul_le_mul_of_nonneg_right hα_le (le_of_lt hq_pos)
    rwa [div_mul_cancel₀ _ hq_ne, mul_comm] at this
  exact_mod_cast le_trans hq_leR (Nat.le_ceil _)

private lemma norm_point_le {n : ℕ} (a : Fin n → ℝ) (q : ℕ) (hq : 0 < q) (p : Fin n → ℤ)
    (happrox : ∀ i, |a i - (p i : ℝ) / (q : ℝ)| ≤ 1) :
    ‖(Fin.cons (q : ℤ) p : Fin (n + 1) → ℤ)‖ ≤ (1 + ∑ i : Fin n, |a i|) * (q : ℝ) := by
  set C : ℝ := 1 + ∑ i : Fin n, |a i|
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsum_nn : 0 ≤ ∑ i : Fin n, |a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hC_nn : 0 ≤ C := by linarith
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_nn (le_of_lt hq_pos))]
  intro k
  refine Fin.cases ?_ ?_ k
  · simp only [Fin.cons_zero]
    rw [Int.norm_eq_abs, Int.cast_natCast, abs_of_pos hq_pos]
    calc
      (q : ℝ) = 1 * (q : ℝ) := by ring
      _ ≤ C * (q : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hq_pos)
  · intro i
    simp only [Fin.cons_succ]
    change |(p i : ℝ)| ≤ C * (q : ℝ)
    have htri : |(p i : ℝ) / (q : ℝ)| ≤ |a i| + 1 := by
      have h1 : |(p i : ℝ) / (q : ℝ)| = |a i - (a i - (p i : ℝ) / (q : ℝ))| := by ring_nf
      rw [h1]
      exact le_trans (abs_sub _ _) (by linarith [happrox i])
    have hp_le : |(p i : ℝ)| ≤ (|a i| + 1) * (q : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right htri (le_of_lt hq_pos)
      rwa [abs_div, abs_of_pos hq_pos, div_mul_cancel₀ _ (ne_of_gt hq_pos)] at h2
    have hai_le : |a i| ≤ ∑ j : Fin n, |a j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
    exact le_trans hp_le (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hq_pos))

end OMA.P_mo_394858_c2

theorem OMA.solution : type_of% @OMA.S_mo_394858_c2.main := by
  intro hSub n hn a hAlg hIndep ε hε
  let δ : ℝ := (n : ℝ) * ε / 2
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ : 0 < δ := by positivity
  obtain ⟨S, hSfin, hSprop, hScover⟩ :=
    hSub (n + 1) (by omega) (OMA.P_mo_394858_c2.linearForms a)
      (OMA.P_mo_394858_c2.linearForms_linearIndependent a)
      (OMA.P_mo_394858_c2.linearForms_isAlgebraic hAlg) δ hδ
  set C : ℝ := 1 + ∑ i : Fin n, |a i|
  have hsum_nn : 0 ≤ ∑ i : Fin n, |a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hC_pos : 0 < C := by linarith
  let Q0 : ℕ := ⌈C⌉₊ + 1
  choose Q_of hQ_of using fun T : hSfin.toFinset =>
    OMA.P_mo_394858_c2.bound_on_proper_subspace a hIndep T.1 (hSprop T.1 (hSfin.mem_toFinset.mp T.2))
  let Q : ℕ := max Q0 (hSfin.toFinset.attach.sup Q_of)
  have hq_bound : ∀ (q : ℕ) (p : Fin n → ℤ), 0 < q →
      (∀ i, |a i - (p i : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ (1 + 1 / (n : ℝ) + ε)) →
      q ≤ Q := by
    intro q p hq happrox
    by_cases hq0 : q ≤ Q0
    · exact le_trans hq0 (le_max_left _ _)
    · have hq_gt : Q0 < q := lt_of_not_ge hq0
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have hq_ge_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hexp_ge_one : 1 ≤ 1 + 1 / (n : ℝ) + ε := by
        linarith [div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (le_of_lt hnR)]
      have hpow_ge_q : (q : ℝ) ≤ (q : ℝ) ^ (1 + 1 / (n : ℝ) + ε) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hq_ge_one hexp_ge_one
      have happrox_q : ∀ i, |a i - (p i : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) := fun i =>
        le_trans (happrox i) (one_div_le_one_div_of_le hq_pos hpow_ge_q)
      have happrox_one : ∀ i, |a i - (p i : ℝ) / (q : ℝ)| ≤ 1 := fun i =>
        le_trans (happrox_q i) (by rw [div_le_one hq_pos]; exact hq_ge_one)
      let x : Fin (n + 1) → ℤ := Fin.cons (q : ℤ) p
      have hx_ne : x ≠ 0 := by
        intro hx0
        have := congr_fun hx0 0
        simp only [x, Fin.cons_zero, Pi.zero_apply, Nat.cast_eq_zero] at this
        omega
      have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hx_norm_le : ‖x‖ ≤ C * (q : ℝ) :=
        OMA.P_mo_394858_c2.norm_point_le a q hq p happrox_one
      have hC_lt_q : C < (q : ℝ) := by
        have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
        have h2 : (⌈C⌉₊ : ℝ) < (Q0 : ℝ) := by exact_mod_cast Nat.lt_succ_self ⌈C⌉₊
        have h3 : (Q0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_gt
        linarith
      have hprod_le :
          ‖∏ k, ∑ j, OMA.P_mo_394858_c2.linearForms a k j * (x j : ℂ)‖ ≤
            (q : ℝ) ^ (-(n : ℝ) * ε) := by
        rw [OMA.P_mo_394858_c2.prod_linearForms_norm a q hq p]
        calc
          (q : ℝ) * ∏ i : Fin n, ((q : ℝ) * |a i - (p i : ℝ) / (q : ℝ)|)
              ≤ (q : ℝ) * ∏ _i : Fin n, ((q : ℝ) * (1 / (q : ℝ) ^ (1 + 1 / (n : ℝ) + ε))) :=
                mul_le_mul_of_nonneg_left
                  (Finset.prod_le_prod (fun _ _ => mul_nonneg (le_of_lt hq_pos) (abs_nonneg _))
                    fun i _ => mul_le_mul_of_nonneg_left (happrox i) (le_of_lt hq_pos))
                  (le_of_lt hq_pos)
          _ = (q : ℝ) * ((q : ℝ) * (1 / (q : ℝ) ^ (1 + 1 / (n : ℝ) + ε))) ^ n := by
                simp
          _ = (q : ℝ) ^ (-(n : ℝ) * ε) := by
                have hq_nn : (0 : ℝ) ≤ (q : ℝ) := le_of_lt hq_pos
                have hinner : (q : ℝ) * (1 / (q : ℝ) ^ (1 + 1 / (n : ℝ) + ε)) =
                    (q : ℝ) ^ (-(1 / (n : ℝ) + ε)) := by
                  rw [one_div, ← Real.rpow_neg hq_nn]
                  conv_lhs => arg 1; rw [← Real.rpow_one (q : ℝ)]
                  rw [← Real.rpow_add hq_pos]
                  congr 1
                  ring
                rw [hinner, ← Real.rpow_natCast, ← Real.rpow_mul hq_nn]
                conv_lhs => arg 1; rw [← Real.rpow_one (q : ℝ)]
                rw [← Real.rpow_add hq_pos]
                congr 1
                field_simp [ne_of_gt hnR]
                ring
      have hpow_lt : (q : ℝ) ^ (-(n : ℝ) * ε) < (C * (q : ℝ)) ^ (-δ) := by
        rw [show -(n : ℝ) * ε = -δ + -δ by simp only [δ]; ring,
          Real.rpow_add hq_pos, Real.mul_rpow (le_of_lt hC_pos) (le_of_lt hq_pos)]
        exact mul_lt_mul_of_pos_right
          (Real.rpow_lt_rpow_of_neg hC_pos hC_lt_q (by linarith))
          (Real.rpow_pos_of_pos hq_pos _)
      have hnorm_le_rpow : (C * (q : ℝ)) ^ (-δ) ≤ ‖x‖ ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos hx_norm_pos hx_norm_le (by linarith)
      obtain ⟨T, hTS, hxT⟩ := hScover x hx_ne (lt_of_le_of_lt hprod_le (lt_of_lt_of_le hpow_lt hnorm_le_rpow))
      have hTfin : T ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr hTS
      have hqT : q ≤ Q_of ⟨T, hTfin⟩ := hQ_of ⟨T, hTfin⟩ q p hq happrox_q hxT
      exact le_trans hqT (le_trans (Finset.le_sup (f := Q_of) (Finset.mem_attach _ ⟨T, hTfin⟩)) (le_max_right _ _))
  let B : ℕ := ⌈C * (Q : ℝ)⌉₊
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(B : ℤ)) (B : ℤ)
  let target : Finset (Fin n → ℚ) :=
    (Finset.Icc 1 Q).biUnion fun q => box.image fun p i => (p i : ℚ) / (q : ℚ)
  refine target.finite_toSet.subset ?_
  rintro r ⟨q, p, hq, hr, happrox⟩
  have hqQ : q ≤ Q := hq_bound q p hq happrox
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ge_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have happrox_one : ∀ i, |a i - (p i : ℝ) / (q : ℝ)| ≤ 1 := by
    intro i
    have hpow_ge_one : (1 : ℝ) ≤ (q : ℝ) ^ (1 + 1 / (n : ℝ) + ε) :=
      Real.one_le_rpow hq_ge_one (by positivity)
    exact le_trans (happrox i) (by rw [div_le_one (lt_of_lt_of_le zero_lt_one hpow_ge_one)]; exact hpow_ge_one)
  have hp_box : p ∈ box := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hnorm_le := OMA.P_mo_394858_c2.norm_point_le a q hq p happrox_one
    have hi_le : ‖(p i : ℤ)‖ ≤ C * (q : ℝ) :=
      le_trans (norm_le_pi_norm (Fin.cons (q : ℤ) p : Fin (n + 1) → ℤ) i.succ) hnorm_le
    have hCQ_le_B : C * (q : ℝ) ≤ (B : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hqQ) (le_of_lt hC_pos)) (Nat.le_ceil _)
    have habs : |(p i : ℝ)| ≤ (B : ℝ) := by
      have : |(p i : ℝ)| = ‖(p i : ℤ)‖ := by simp [Int.norm_eq_abs]
      linarith
    have hpair := abs_le.mp habs
    exact ⟨by exact_mod_cast hpair.1, by exact_mod_cast hpair.2⟩
  rw [Finset.mem_coe, Finset.mem_biUnion]
  refine ⟨q, Finset.mem_Icc.mpr ⟨hq, hqQ⟩, ?_⟩
  rw [Finset.mem_image]
  exact ⟨p, hp_box, funext fun i => (hr i).symm⟩
