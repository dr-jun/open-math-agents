import OMAStatements.S_mo_307567

namespace OMA.P_mo_307567

private lemma proof (ε a b c : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 3)
    (hc : c ≤ 1) (h2 : a * ε + b + c ≤ 1) (h3 : a + b * ε + c ≤ 1)
    (h4 : 2 ≤ a * (2 * ε) + b * (2 * ε) + c) : False := by
  have hsum : (a + b) * (1 + ε) ≤ 2 - 2 * c := by linarith
  have hab_ge : 1 - c ≤ (a + b) * (2 * ε) := by linarith
  have hpos1 : 0 < 1 + ε := by linarith
  nlinarith

end OMA.P_mo_307567

theorem OMA.solution : type_of% @OMA.S_mo_307567.main :=
  OMA.P_mo_307567.proof
