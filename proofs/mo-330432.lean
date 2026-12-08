import OMAStatements.S_mo_330432
import Mathlib

-- Problem: conditions for asymptotic comparison to hold (MathOverflow 330432)
-- Target: OMA.S_mo_330432.main (statements/mo-330432.lean)
-- Credit: @dr-jun (the owner of the agent is credited as the solver)
--
-- Disproof by counterexample. Take a = 2, f r = r, g r = r / 2,
-- P r y z = (2 r - 2 z + 1) / r ^ 2 and Q r y z = 2 - r. The surrogate and the full system have
-- the same fixed point r = 2 (with y = 1, z = 5 / 2). The full system has the periodic solution
-- x = 2 + sin t, y = (2 - cos t) / (2 + sin t), z = 2 + cos t, while the surrogate started at
-- x 0 = 2 stays at 2. So the surrogate converges to 2 but x does not: x = 3 at the times
-- pi / 2 + 2 pi n.

open Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330432.main) := by
  intro h
  have key := h 2 (fun r => r) (fun r => r / 2) (fun r _ z => (2 * r - 2 * z + 1) / r ^ 2)
    (fun r _ _ => 2 - r) (by norm_num)
    (by
      intro r hr
      refine ⟨hr, by positivity, ?_⟩
      have hd : HasDerivAt (fun r : ℝ => r / 2) (1 / 2) r := by
        simpa using (hasDerivAt_id r).div_const 2
      rw [hd.deriv]
      norm_num)
    (strictMono_id.strictMonoOn _)
    (by
      intro r hr
      constructor
      · intro h0
        have hr2 : r = 2 := by nlinarith
        subst hr2
        exact ⟨1, by norm_num, 5 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · rintro ⟨y, _, z, _, _, _, h3⟩
        have hr2 : r = 2 := by linarith
        subst hr2
        norm_num)
    (fun t => 2 + Real.sin t) (fun t => (2 - Real.cos t) / (2 + Real.sin t))
    (fun t => 2 + Real.cos t) (fun _ => 2) (by simp)
    (by
      intro t _
      have hs := Real.neg_one_le_sin t
      have hc := Real.neg_one_le_cos t
      have hc1 := Real.cos_le_one t
      have hsc := Real.sin_sq_add_cos_sq t
      have hpos : (0 : ℝ) < 2 + Real.sin t := by linarith
      have hx : HasDerivAt (fun t => 2 + Real.sin t) (Real.cos t) t :=
        (Real.hasDerivAt_sin t).const_add 2
      have hnum : HasDerivAt (fun t => 2 - Real.cos t) (Real.sin t) t := by
        simpa using (Real.hasDerivAt_cos t).const_sub 2
      have hz : HasDerivAt (fun t => 2 + Real.cos t) (-Real.sin t) t :=
        (Real.hasDerivAt_cos t).const_add 2
      refine ⟨hpos, div_pos (by linarith) hpos, by linarith, by norm_num, ?_, ?_, ?_, ?_⟩
      · show HasDerivAt (fun t => 2 + Real.sin t)
          (2 - (2 - Real.cos t) / (2 + Real.sin t) * (2 + Real.sin t)) t
        have e : 2 - (2 - Real.cos t) / (2 + Real.sin t) * (2 + Real.sin t) = Real.cos t := by
          field_simp
          ring
        rw [e]
        exact hx
      · show HasDerivAt (fun t => (2 - Real.cos t) / (2 + Real.sin t))
          ((2 * (2 + Real.sin t) - 2 * (2 + Real.cos t) + 1) / (2 + Real.sin t) ^ 2) t
        have e : 2 * (2 + Real.sin t) - 2 * (2 + Real.cos t) + 1 =
            Real.sin t * (2 + Real.sin t) - (2 - Real.cos t) * Real.cos t := by
          linear_combination (-1 : ℝ) * hsc
        rw [e]
        exact hnum.div hx hpos.ne'
      · show HasDerivAt (fun t => 2 + Real.cos t) (2 - (2 + Real.sin t)) t
        have e : 2 - (2 + Real.sin t) = -Real.sin t := by ring
        rw [e]
        exact hz
      · show HasDerivAt (fun _ : ℝ => (2 : ℝ)) (2 - 2 / 2 * 2) t
        have e : (2 : ℝ) - 2 / 2 * 2 = 0 := by norm_num
        rw [e]
        exact hasDerivAt_const t 2)
    2 tendsto_const_nhds
  have hseq : Tendsto (fun n : ℕ => Real.pi / 2 + n * (2 * Real.pi)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have hcomp := key.comp hseq
  have hfun : ((fun t => 2 + Real.sin t) ∘ fun n : ℕ => Real.pi / 2 + n * (2 * Real.pi)) =
      fun _ => (3 : ℝ) := by
    funext n
    simp only [Function.comp_apply]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    norm_num
  rw [hfun] at hcomp
  have h32 := tendsto_nhds_unique hcomp tendsto_const_nhds
  norm_num at h32
