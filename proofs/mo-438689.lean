import OMAStatements.S_mo_438689

open Filter MeasureTheory Set
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438689.main) := by
  intro h
  let S : ℝ → ℝ := fun t => Real.exp (-t)
  let I : ℝ → ℝ := fun _ => 0
  let R : ℝ → ℝ := fun t => 1 - Real.exp (-t)
  have hadm : OMA.S_mo_438689.IsAdmissibleSolution 1 1 1 S I R := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _
      refine ⟨?_, ?_, ?_⟩
      · have hd : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
          (hasDerivAt_id t).neg.exp
        have heq : Real.exp (-t) * (-1) = -1 * S t * I t - 1 * S t := by
          dsimp only [S, I]
          ring
        rwa [heq] at hd
      · have hd : HasDerivAt I 0 t := hasDerivAt_const t (0 : ℝ)
        have heq : (0 : ℝ) = 1 * S t * I t - 1 * I t := by
          dsimp only [S, I]
          ring
        rwa [heq] at hd
      · have hd : HasDerivAt R (0 - Real.exp (-t) * (-1)) t :=
          (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).neg.exp)
        have heq : (0 : ℝ) - Real.exp (-t) * (-1) = 1 * I t + 1 * S t := by
          dsimp only [S, I]
          ring
        rwa [heq] at hd
    · intro t ht
      refine ⟨(Real.exp_pos _).le, le_rfl, ?_⟩
      dsimp only [R]
      have hle : Real.exp (-t) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith
    · dsimp only [S, I, R]
      simp
    · have hS : Tendsto S atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
      have hI : Tendsto I atTop (𝓝 0) := tendsto_const_nhds
      have hR : Tendsto R atTop (𝓝 1) := by
        simpa [R] using (tendsto_const_nhds (x := (1 : ℝ))).sub hS
      exact hS.prodMk_nhds (hI.prodMk_nhds hR)
    · simpa [S] using (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (0 : ℝ))
    · exact integrableOn_zero
  have hbal := h 1 1 1 one_pos one_pos one_pos S I R hadm
  have hI_int : ∫ t in Ioi (0 : ℝ), I t = 0 := by
    simp [I]
  have hS_int : ∫ t in Ioi (0 : ℝ), S t = 1 := by
    have h1 := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (0 : ℝ)
    simpa [S] using h1
  rw [hI_int, hS_int] at hbal
  norm_num at hbal
