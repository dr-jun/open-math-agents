import OMAStatements.S_arxiv_2004_14497

open Filter MeasureTheory OMA.S_arxiv_2004_14497
open scoped BigOperators

private lemma weightedNorm_nonneg {n : ℕ} (w u : Fin n → ℝ) (p : ℝ) :
    0 ≤ weightedNorm w u p := by
  unfold weightedNorm
  apply Real.rpow_nonneg
  refine Finset.sum_nonneg fun i _ => ?_
  have hwM : 0 ≤ weightMass w := Finset.sum_nonneg fun j _ => abs_nonneg (w j)
  exact mul_nonneg (div_nonneg (abs_nonneg _) hwM) (Real.rpow_nonneg (abs_nonneg _) _)

private lemma pointwise_holder_bound {n : ℕ} (w u v : Fin n → ℝ) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    |∑ i, w i * (u i * v i)| ≤
      weightMass w * weightedNorm w u p * weightedNorm w v q := by
  have hM_nn : 0 ≤ weightMass w := Finset.sum_nonneg fun j _ => abs_nonneg (w j)
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · have hzero : ∀ i : Fin n, w i = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (w j))).mp hM0.symm
      intro i
      exact abs_eq_zero.mp (h i (Finset.mem_univ i))
    simp [hzero, ← hM0]
  · set M := weightMass w
    let f : Fin n → ℝ := fun i => (|w i| / M) ^ (1 / p) * |u i|
    let g : Fin n → ℝ := fun i => (|w i| / M) ^ (1 / q) * |v i|
    have htri : |∑ i, w i * (u i * v i)| ≤ M * ∑ i, f i * g i := by
      calc |∑ i, w i * (u i * v i)|
          ≤ ∑ i, |w i * (u i * v i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, M * (f i * g i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [f, g, abs_mul]
            by_cases hwi : w i = 0
            · have hp0 : p⁻¹ ≠ 0 := inv_ne_zero hpq.pos.ne'
              simp [hwi, Real.zero_rpow hp0]
            · have hpos : 0 < |w i| / M := div_pos (abs_pos.mpr hwi) hMpos
              have hrpow :
                  (|w i| / M) ^ (1 / p) * (|w i| / M) ^ (1 / q) = |w i| / M := by
                rw [← Real.rpow_add hpos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
              calc |w i| * (|u i| * |v i|)
                  = M * ((|w i| / M) * (|u i| * |v i|)) := by
                      field_simp [hMpos.ne']
                _ = M * (((|w i| / M) ^ (1 / p) * (|w i| / M) ^ (1 / q)) *
                      (|u i| * |v i|)) := by rw [hrpow]
                _ = M * (((|w i| / M) ^ (1 / p) * |u i|) *
                      ((|w i| / M) ^ (1 / q) * |v i|)) := by ring
        _ = M * ∑ i, f i * g i := by rw [← Finset.mul_sum]
    have hhold := Real.inner_le_Lp_mul_Lq Finset.univ f g hpq
    have hf_eq : (∑ i : Fin n, |f i| ^ p) ^ (1 / p) = weightedNorm w u p := by
      unfold weightedNorm
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hf_nn : 0 ≤ f i := mul_nonneg
        (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hMpos.le) _) (abs_nonneg _)
      rw [abs_of_nonneg hf_nn]
      simp only [f]
      rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hMpos.le) _) (abs_nonneg _),
        ← Real.rpow_mul (div_nonneg (abs_nonneg _) hMpos.le),
        one_div_mul_cancel hpq.pos.ne', Real.rpow_one]
    have hg_eq : (∑ i : Fin n, |g i| ^ q) ^ (1 / q) = weightedNorm w v q := by
      unfold weightedNorm
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hg_nn : 0 ≤ g i := mul_nonneg
        (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hMpos.le) _) (abs_nonneg _)
      rw [abs_of_nonneg hg_nn]
      simp only [g]
      rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hMpos.le) _) (abs_nonneg _),
        ← Real.rpow_mul (div_nonneg (abs_nonneg _) hMpos.le),
        one_div_mul_cancel hpq.symm.pos.ne', Real.rpow_one]
    rw [hf_eq, hg_eq] at hhold
    calc |∑ i, w i * (u i * v i)|
        ≤ M * ∑ i, f i * g i := htri
      _ ≤ M * (weightedNorm w u p * weightedNorm w v q) :=
          mul_le_mul_of_nonneg_left hhold hMpos.le
      _ = M * weightedNorm w u p * weightedNorm w v q := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_14497.main := by
  intro Ω _ μ _ c w u v p q hpq hmass ε hε
  obtain ⟨C, hC, hEv⟩ := hmass ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hEv] with n hn
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  change C * |c n * weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q| <
    |∑ i, w n ω i * (u n ω i * v n ω i)| at hω
  change C * |c n| < |weightMass (w n ω)|
  have hU : 0 ≤ weightedNorm (w n ω) (u n ω) p := weightedNorm_nonneg _ _ _
  have hV : 0 ≤ weightedNorm (w n ω) (v n ω) q := weightedNorm_nonneg _ _ _
  have hM : 0 ≤ weightMass (w n ω) := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hpt := pointwise_holder_bound (w n ω) (u n ω) (v n ω) hpq
  have hlt : C * |c n| * (weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q) <
      weightMass (w n ω) * (weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q) := by
    have habs : |c n * weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q| =
        |c n| * (weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hU, abs_of_nonneg hV, mul_assoc]
    rw [habs] at hω
    linarith
  have hUV_pos : 0 < weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q := by
    by_contra hle
    push Not at hle
    have hUV0 : weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q = 0 :=
      le_antisymm hle (mul_nonneg hU hV)
    rw [hUV0, mul_zero, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  have hlt' : C * |c n| < weightMass (w n ω) := lt_of_mul_lt_mul_right hlt hUV_pos.le
  rwa [abs_of_nonneg hM]
