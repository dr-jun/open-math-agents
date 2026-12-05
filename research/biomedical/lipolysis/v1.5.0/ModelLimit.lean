import DepletionTime

namespace LipolysisClock
open Filter Set Real
open scoped Topology

/-- For a family of nonnegative solutions with the same K,L,V and initial
conditions, select the actual passage times, using only the initial-value
model. The unreleased fatty-acid fraction at those times is M/κ. -/
theorem source_depletion_limit {K L V M : ℝ} {s q : ℝ → ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hM : 0 < M)
    (models : ∀ κ > 0, ∀ T ≥ 0, Source K L V κ T (s κ) (q κ)) :
    ∃ times : ℝ → ℝ, (∀ κ > M, 0 ≤ times κ ∧ pool L (s κ) (q κ) (times κ) = M/κ) ∧
      Tendsto (fun κ => times κ/log κ) atTop (𝓝 (2*K)) := by
  let a := min (1/(2*(K+1))) (L*V/(1+2*L))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hits κ (hk : M < κ) :=
    unique_passage hK hL hV (hM.trans hk) ha (min_le_left _ _) (min_le_right _ _)
      (show M/κ ∈ Ioo (0:ℝ) 1 from ⟨div_pos hM (hM.trans hk),(div_lt_one (hM.trans hk)).mpr hk⟩)
      (models κ (hM.trans hk))
  classical
  let times := fun κ => if hk : M < κ then (hits κ hk).exists.choose else 0
  have spec κ (hk : M < κ) := (hits κ hk).exists.choose_spec
  refine ⟨times,?_,?_⟩
  · intro κ hk; simpa [times,hk] using And.intro (spec κ hk).1 (spec κ hk).2.1
  · apply log_clock_limit hM (C := 2*(1/(2*L)+V*(K+1))/(a*sqrt (K*V*M)))
    filter_upwards [eventually_gt_atTop M] with κ hk
    simpa only [times,dif_pos hk] using
      depletion_clock hK hL hV (hM.trans hk) ha hM (spec κ hk).2.2
end LipolysisClock
