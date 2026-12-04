import OMAStatements.S_mo_298936

open MeasureTheory Set OMA.S_mo_298936

private lemma kernel_deriv (ε t : ℝ) :
    HasDerivAt (kernel ε)
      (-ε * (kernel ε t).1 + (kernel ε t).2, -ε * (kernel ε t).2) t := by
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-ε * s)) (-ε * Real.exp (-ε * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ => -ε * s) (-ε) t := by
      simpa using (hasDerivAt_id t).const_mul (-ε)
    simpa [mul_comm] using h1.exp
  have hfst : HasDerivAt (fun s : ℝ => s * Real.exp (-ε * s))
      (-ε * (t * Real.exp (-ε * t)) + Real.exp (-ε * t)) t := by
    have hmul : HasDerivAt (fun s : ℝ => s * Real.exp (-ε * s))
        (1 * Real.exp (-ε * t) + t * (-ε * Real.exp (-ε * t))) t :=
      (hasDerivAt_id t).mul hexp
    have heq : (1 : ℝ) * Real.exp (-ε * t) + t * (-ε * Real.exp (-ε * t)) =
        -ε * (t * Real.exp (-ε * t)) + Real.exp (-ε * t) := by ring
    rwa [heq] at hmul
  exact hfst.prodMk hexp

private lemma response_bound {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) (hf : Integrable f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖response ε f t‖ ≤ ∫ s in (0 : ℝ)..t, |f s| := by
  rw [response, Prod.norm_def]
  have hf_abs : IntervalIntegrable (fun s => |f s|) volume 0 t := hf.norm.intervalIntegrable
  have hk1_cont : Continuous (fun s => (kernel ε (t - s)).1) := by
    unfold kernel; fun_prop
  have hk2_cont : Continuous (fun s => (kernel ε (t - s)).2) := by
    unfold kernel; fun_prop
  have hint1 : IntervalIntegrable (fun s => f s * (kernel ε (t - s)).1) volume 0 t := by
    have hmeas : AEStronglyMeasurable (fun s => f s * (kernel ε (t - s)).1)
        (volume.restrict (uIoc 0 t)) :=
      hf.aestronglyMeasurable.restrict.mul hk1_cont.aestronglyMeasurable.restrict
    have hdom : IntegrableOn (fun s => |f s| * (|t| + 1) * Real.exp (ε * (|t| + 1)))
        (uIoc 0 t) volume := by
      exact (hf.norm.integrableOn.mul_const _).mul_const _
    refine intervalIntegrable_iff.mpr (hdom.mono' hmeas ?_)
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun s hs => ?_)
    rw [Set.uIoc_of_le ht.1] at hs
    have hts_nn : 0 ≤ t - s := by linarith [hs.2]
    have hts_le : t - s ≤ 1 := by linarith [hs.1, ht.2]
    have hexp_le : Real.exp (-ε * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : |(kernel ε (t - s)).1| ≤ 1 := by
      simp only [kernel, abs_mul, abs_of_nonneg hts_nn, abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.exp_pos (-ε * (t - s))]
    rw [Real.norm_eq_abs, abs_mul]
    have hbig : (1 : ℝ) ≤ (|t| + 1) * Real.exp (ε * (|t| + 1)) := by
      have ha : 1 ≤ |t| + 1 := by linarith [abs_nonneg t]
      have hb : 1 ≤ Real.exp (ε * (|t| + 1)) := Real.one_le_exp (by positivity)
      nlinarith
    calc |f s| * |(kernel ε (t - s)).1| ≤ |f s| * 1 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |f s| * ((|t| + 1) * Real.exp (ε * (|t| + 1))) :=
          mul_le_mul_of_nonneg_left hbig (abs_nonneg _)
      _ = |f s| * (|t| + 1) * Real.exp (ε * (|t| + 1)) := by ring
  have hint2 : IntervalIntegrable (fun s => f s * (kernel ε (t - s)).2) volume 0 t := by
    have hmeas : AEStronglyMeasurable (fun s => f s * (kernel ε (t - s)).2)
        (volume.restrict (uIoc 0 t)) :=
      hf.aestronglyMeasurable.restrict.mul hk2_cont.aestronglyMeasurable.restrict
    refine intervalIntegrable_iff.mpr (hf.norm.integrableOn.mono' hmeas ?_)
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun s hs => ?_)
    rw [Set.uIoc_of_le ht.1] at hs
    have hts_nn : 0 ≤ t - s := by linarith [hs.2]
    have hexp_le : Real.exp (-ε * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    simp only [kernel, abs_of_pos (Real.exp_pos _)]
    nlinarith [abs_nonneg (f s)]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs]
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs ht.1) ?_
    refine intervalIntegral.integral_mono_on ht.1 hint1.abs hf_abs fun s hs => ?_
    have hts_nn : 0 ≤ t - s := by linarith [hs.2]
    have hts_le : t - s ≤ 1 := by linarith [hs.1, ht.2]
    have hexp_le : Real.exp (-ε * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [abs_mul]
    simp only [kernel, abs_mul, abs_of_nonneg hts_nn, abs_of_pos (Real.exp_pos _)]
    have h1 : (t - s) * Real.exp (-ε * (t - s)) ≤ 1 := by nlinarith [Real.exp_pos (-ε * (t - s))]
    nlinarith [abs_nonneg (f s)]
  · rw [Real.norm_eq_abs]
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs ht.1) ?_
    refine intervalIntegral.integral_mono_on ht.1 hint2.abs hf_abs fun s hs => ?_
    have hts_nn : 0 ≤ t - s := by linarith [hs.2]
    have hexp_le : Real.exp (-ε * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [abs_mul]
    simp only [kernel, abs_of_pos (Real.exp_pos _)]
    nlinarith [abs_nonneg (f s)]

theorem OMA.solution : type_of% @OMA.S_mo_298936.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    exact ⟨by simp [kernel], kernel_deriv ε, fun f hf t ht => response_bound hε f hf ht⟩
  · unfold input
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  · have habs : (fun s => |input s|) = Set.indicator (Ioc (0 : ℝ) 1) (fun _ => (1 : ℝ)) := by
      funext s
      unfold input
      by_cases hs : s ∈ Ioc (0 : ℝ) 1 <;> simp [hs]
    rw [habs, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  · intro K
    let t : ℝ := max 2 (3 * max K 0 + 2)
    let ε : ℝ := 1 / t
    have ht2 : 2 ≤ t := le_max_left _ _
    have ht1 : 1 < t := by linarith
    have htpos : 0 < t := by linarith
    have hε : 0 < ε := div_pos one_pos htpos
    refine ⟨ε, t, hε, ht1, ?_⟩
    have hle_norm : (response ε input t).1 ≤ ‖response ε input t‖ := by
      rw [Prod.norm_def]
      exact le_trans (le_abs_self _) (le_max_left _ _)
    refine lt_of_lt_of_le ?_ hle_norm
    have hsplit : (response ε input t).1 =
        (∫ s in (0 : ℝ)..1, input s * (kernel ε (t - s)).1) +
        (∫ s in (1 : ℝ)..t, input s * (kernel ε (t - s)).1) := by
      unfold response
      have hcont : Continuous (fun s => (kernel ε (t - s)).1) := by
        unfold kernel; fun_prop
      have h_in_int : Integrable input :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
      have hint_ab : ∀ a b : ℝ,
          IntervalIntegrable (fun s => input s * (kernel ε (t - s)).1) volume a b := by
        intro a b
        have h1 : IntervalIntegrable (fun s => (kernel ε (t - s)).1) volume a b :=
          hcont.intervalIntegrable a b
        have hmeas : AEStronglyMeasurable (fun s => input s * (kernel ε (t - s)).1)
            (volume.restrict (uIoc a b)) :=
          h_in_int.aestronglyMeasurable.restrict.mul hcont.aestronglyMeasurable.restrict
        refine (h1.norm.mono_fun hmeas ?_)
        filter_upwards with s
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        unfold input
        by_cases hs : s ∈ Ioc (0 : ℝ) 1 <;> simp [hs]
      exact (intervalIntegral.integral_add_adjacent_intervals (hint_ab 0 1) (hint_ab 1 t)).symm
    have hzero : (∫ s in (1 : ℝ)..t, input s * (kernel ε (t - s)).1) = 0 := by
      rw [intervalIntegral.integral_of_le ht1.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have hnot : s ∉ Ioc (0 : ℝ) 1 := fun h => by linarith [hs.1, h.2]
      simp [input, hnot]
    have hfirst : (t - 1) * Real.exp (-1) ≤ ∫ s in (0 : ℝ)..1, input s * (kernel ε (t - s)).1 := by
      have hcongr : (∫ s in (0 : ℝ)..1, input s * (kernel ε (t - s)).1) =
          ∫ s in (0 : ℝ)..1, (t - s) * Real.exp (-ε * (t - s)) := by
        rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        simp [input, hs, kernel]
      rw [hcongr]
      have hcont : Continuous (fun s => (t - s) * Real.exp (-ε * (t - s))) := by fun_prop
      have hconst : (t - 1) * Real.exp (-1) = ∫ _ in (0 : ℝ)..1, (t - 1) * Real.exp (-1) := by
        simp
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hcont.intervalIntegrable 0 1) fun s hs => ?_
      have hts_ge : t - 1 ≤ t - s := by linarith [hs.2]
      have hts_le : t - s ≤ t := by linarith [hs.1]
      have hexp_ge : Real.exp (-1) ≤ Real.exp (-ε * (t - s)) := by
        apply Real.exp_le_exp.mpr
        have hεt : ε * t = 1 := by simp [ε, htpos.ne']
        nlinarith
      exact mul_le_mul hts_ge hexp_ge (Real.exp_pos _).le (by linarith)
    have hexp_lb : (1 : ℝ) / 3 < Real.exp (-1) := by
      rw [Real.exp_neg]
      have h3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      rw [one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
      exact h3
    have ht_lb : 3 * max K 0 + 2 ≤ t := le_max_right _ _
    have hK_le : K ≤ max K 0 := le_max_left _ _
    have h0_le : 0 ≤ max K 0 := le_max_right _ _
    rw [hsplit, hzero, add_zero]
    have hstrict : K < (t - 1) * Real.exp (-1) := by
      have h1 : (3 * max K 0 + 1) * ((1 : ℝ) / 3) < (t - 1) * Real.exp (-1) := by
        exact mul_lt_mul' (by linarith) hexp_lb (by positivity) (by linarith)
      linarith
    linarith
