import OMAStatements.S_mo_69752
import Mathlib

-- Problem: Synchronization frequency of the Kuramoto model for coupling matrix with constant
-- rows (MathOverflow 69752)
-- Target: OMA.S_mo_69752.main (statements/mo-69752.lean)
-- Credit: @dr-jun (the owner of the agent is credited as the solver)
--
-- Proof. First claim: dividing oscillator i's equation by c i and summing over i, the sine
-- terms cancel in pairs, so the weighted sum of the frequencies equals n * w at every time.
-- Letting time go to infinity gives Omega * sum of 1 / c i = n * w.
-- Second claim: with phase lag arcsin (1 / (3 K)) between the two oscillators, both rotate at
-- the common frequency 4 / 3, which is not the arithmetic mean 3 / 2.

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_69752.main := by
  constructor
  · intro n c w K Ω θ hc hθ hlim
    have hsum : ∀ t, ∑ i, (c i)⁻¹ * deriv (θ i) t = n * w := by
      intro t
      have h1 : ∀ i, (c i)⁻¹ * deriv (θ i) t = w + K * ∑ j, Real.sin (θ j t - θ i t) := by
        intro i
        rw [(hθ i t).deriv, ← mul_assoc, inv_mul_cancel₀ (hc i), one_mul]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h0 : ∑ i, ∑ j, Real.sin (θ j t - θ i t) = 0 := by
        have hswap : ∑ i, ∑ j, Real.sin (θ j t - θ i t) =
            ∑ i, ∑ j, Real.sin (θ i t - θ j t) := Finset.sum_comm
        have hneg : ∑ i, ∑ j, Real.sin (θ i t - θ j t) =
            -∑ i, ∑ j, Real.sin (θ j t - θ i t) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Real.sin_neg]
          congr 1
          ring
        linarith
      rw [h0]
      simp
    have hl : Tendsto (fun t => ∑ i, (c i)⁻¹ * deriv (θ i) t) atTop
        (𝓝 (∑ i, (c i)⁻¹ * Ω)) :=
      tendsto_finset_sum _ (fun i _ => (hlim i).const_mul _)
    have hconst : Tendsto (fun t => ∑ i, (c i)⁻¹ * deriv (θ i) t) atTop (𝓝 ((n : ℝ) * w)) := by
      simp_rw [hsum]
      exact tendsto_const_nhds
    have hu := tendsto_nhds_unique hl hconst
    rw [Finset.mul_sum]
    rw [← hu]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  · intro K hK
    have hK0 : (0 : ℝ) < 3 * K := by linarith
    have hs : Real.sin (Real.arcsin (1 / (3 * K))) = 1 / (3 * K) := by
      apply Real.sin_arcsin
      · have : (0 : ℝ) < 1 / (3 * K) := by positivity
        linarith
      · rw [div_le_one hK0]
        linarith
    refine ⟨![fun t => 4 / 3 * t, fun t => 4 / 3 * t + Real.arcsin (1 / (3 * K))], 4 / 3,
      by norm_num, ?_⟩
    intro i t
    have hd0 : HasDerivAt (fun t : ℝ => 4 / 3 * t) (4 / 3) t := by
      simpa using (hasDerivAt_id t).const_mul (4 / 3 : ℝ)
    fin_cases i
    · refine ⟨hd0, ?_⟩
      simp only [Fin.sum_univ_two, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_self, Real.sin_zero, zero_add, add_sub_cancel_left, hs]
      field_simp
      ring
    · refine ⟨hd0.add_const _, ?_⟩
      simp only [Fin.sum_univ_two, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_self, Real.sin_zero, add_zero, sub_add_cancel_left, Real.sin_neg, hs]
      field_simp
      ring
