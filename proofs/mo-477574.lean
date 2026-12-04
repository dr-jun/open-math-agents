import OMAStatements.S_mo_477574

/-! A fair choice between two perfect matchings. Local proof for the target in PR #154069. -/
namespace CellGraphProof
open OMA.S_mo_477574 MeasureTheory ProbabilityTheory
open scoped ENNReal

private def partner (b : Bool) : Fin 4 → Fin 4 :=
  if b then ![1,0,3,2] else ![2,3,0,1]

private lemma partner_twice (b : Bool) (i : Fin 4) : partner b (partner b i) = i := by
  cases b <;> fin_cases i <;> decide

private def matching (b : Bool) : SimpleGraph (Fin 4) where
  Adj i j := partner b i = j
  symm := ⟨by intro i j h; change partner b i = j at h; subst j; exact partner_twice b i⟩
  loopless := ⟨by intro i; cases b <;> fin_cases i <;> decide⟩

private lemma matching_degree (b : Bool) (v : Fin 4) : graphDegree (matching b) v = 1 := by
  have hs : (matching b).neighborSet v = {partner b v} := by
    ext i
    exact eq_comm
  simp [graphDegree, hs]

private lemma poisson_gap : poissonMeasure 1 {1} + (1 / 2 : ℝ≥0∞) < 1 := by
  have he : Real.exp (-1) < 1/2 := by
    rw [Real.exp_neg]
    simpa [one_div] using (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).2 Real.exp_one_gt_two
  rw [poissonMeasure_singleton]
  norm_num only [NNReal.coe_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one, div_one]
  have h := (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < 1)).mpr
    (show Real.exp (-1) + 1/2 < 1 by linarith)
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (by norm_num)] at h
  simpa [ENNReal.ofReal_div_of_pos] using h

private theorem solution : type_of% @OMA.S_mo_477574.main := by
  let U := PMF.uniformOfFintype Bool
  refine ⟨U.map matching, ⟨matching true, matching false, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have he := congrArg (fun g : SimpleGraph (Fin 4) => g.Adj 0 1) h
    have h1 : (matching true).Adj 0 1 := rfl
    have h2 : ¬ (matching false).Adj 0 1 := by change ¬ ((2 : Fin 4) = 1); decide
    exact h2 (he.mp h1)
  · apply (PMF.mem_support_map_iff ..).mpr
    exact ⟨true, PMF.mem_support_uniformOfFintype _, rfl⟩
  · apply (PMF.mem_support_map_iff ..).mpr
    exact ⟨false, PMF.mem_support_uniformOfFintype _, rfl⟩
  · intro v
    have hm : (U.map matching).map (graphDegree · v) = PMF.pure 1 := by
      rw [PMF.map_comp]
      have hc : (fun G => graphDegree G v) ∘ matching = Function.const Bool 1 :=
        funext (fun b => matching_degree b v)
      rw [hc, PMF.map_const]
    exact ⟨hm, by simpa [hm] using poisson_gap⟩

end CellGraphProof

theorem OMA.solution : type_of% @OMA.S_mo_477574.main := CellGraphProof.solution
