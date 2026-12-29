import OMAStatements.S_mo_257494

namespace OMA.P_mo_257494

private lemma proof :
    (∀ x : ℝ, x < 0 → OMA.S_mo_257494.F x = 0) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 3 / 4 → OMA.S_mo_257494.F x = (3 / 4 - x) ^ 2 / 2) ∧
    ¬ ContinuousAt OMA.S_mo_257494.F 0 := by
  have hneg : ∀ x : ℝ, x < 0 → OMA.S_mo_257494.F x = 0 := by
    intro x hx
    unfold OMA.S_mo_257494.F
    simp [show ¬ (0 ≤ x) by linarith]
  have hpos : ∀ x : ℝ, 0 ≤ x → x ≤ 3 / 4 → OMA.S_mo_257494.F x = (3 / 4 - x) ^ 2 / 2 := by
    intro x hx0 hx1
    unfold OMA.S_mo_257494.F
    have hsimp : (fun v : ℝ => if 0 ≤ v + x - v then max (v - 1 / 4 - x) 0 else 0) =
        fun v => max (v - (1 / 4 + x)) 0 := by
      ext v
      have : v + x - v = x := by ring
      rw [this, if_pos hx0]
      congr 1; ring
    rw [hsimp]
    set a := (1 / 4 : ℝ) + x
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have ha1 : a ≤ 1 := by dsimp [a]; linarith
    have hc : Continuous (fun v : ℝ => max (v - a) 0) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
      (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a 1)]
    have hzero : ∫ v in (0 : ℝ)..a, max (v - a) 0 = 0 := by
      rw [intervalIntegral.integral_of_le ha0]
      apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
      intro v hv
      exact max_eq_right (by linarith [hv.2])
    have hlin : ∫ v in a..1, max (v - a) 0 = ∫ v in a..1, (v - a) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le ha1] at hv
      exact max_eq_left (by linarith [hv.1])
    rw [hzero, zero_add, hlin]
    have hderiv : ∀ v ∈ Set.uIcc a 1, HasDerivAt (fun t : ℝ => (t - a) ^ 2 / 2) (v - a) v := by
      intro v _
      have h1 : HasDerivAt (fun t : ℝ => t - a) 1 v := (hasDerivAt_id v).sub_const a
      have h2 := (h1.pow 2).div_const 2
      simpa using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((continuous_id.sub continuous_const).intervalIntegrable a 1)]
    dsimp [a]; ring
  refine ⟨hneg, hpos, ?_⟩
  intro hcont
  have hlim_neg : Filter.Tendsto OMA.S_mo_257494.F (nhdsWithin 0 (Set.Iio 0)) (nhds 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => (hneg x hx).symm)
  have hlim0 : Filter.Tendsto OMA.S_mo_257494.F (nhdsWithin 0 (Set.Iio 0)) (nhds (OMA.S_mo_257494.F 0)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hf0 : OMA.S_mo_257494.F 0 = 0 := tendsto_nhds_unique hlim0 hlim_neg
  have := hpos 0 le_rfl (by norm_num)
  linarith

end OMA.P_mo_257494

theorem OMA.solution : type_of% @OMA.S_mo_257494.main :=
  OMA.P_mo_257494.proof
