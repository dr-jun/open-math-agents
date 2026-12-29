import OMAStatements.S_mo_245013

namespace OMA.P_mo_245013

private lemma proof :
    (∀ p : ℝ × ℝ, OMA.S_mo_245013.feasible p → p.2 ≤ 1) ∧
    (∃ p : ℝ × ℝ, OMA.S_mo_245013.feasible p ∧ p.2 = 1) ∧
    (∀ p : ℝ × ℝ, OMA.S_mo_245013.feasible p → ∃ q r : ℝ × ℝ,
      OMA.S_mo_245013.feasible q ∧ OMA.S_mo_245013.feasible r ∧ q ≠ r ∧
      p.1 = (q.1 + r.1) / 2 ∧ p.2 = (q.2 + r.2) / 2) := by
  refine ⟨fun p hp => hp.2, ⟨(0, 1), ⟨by norm_num, le_rfl⟩, rfl⟩, fun p hp => ?_⟩
  refine ⟨(p.1 - 1, p.2), (p.1 + 1, p.2), hp, hp, ?_, by ring, by ring⟩
  intro h
  have := congrArg Prod.fst h
  linarith

end OMA.P_mo_245013

theorem OMA.solution : type_of% @OMA.S_mo_245013.main :=
  OMA.P_mo_245013.proof
