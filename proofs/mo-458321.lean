import OMAStatements.S_mo_458321

namespace OMA.P_mo_458321

private lemma proof (x lo hi : ℝ) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    ((1 + ((lo + hi) / 2 - 1) ≤ x) →
      (lo + hi) / 2 ≤ x ∧ x ≤ hi ∧ hi - (lo + hi) / 2 = (hi - lo) / 2) ∧
    (¬ (1 + ((lo + hi) / 2 - 1) ≤ x) →
      lo ≤ x ∧ x ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 - lo = (hi - lo) / 2) :=
  ⟨fun h => ⟨by linarith, h2, by ring⟩, fun h => ⟨h1, by linarith, by ring⟩⟩

end OMA.P_mo_458321

theorem OMA.solution : type_of% @OMA.S_mo_458321.main :=
  OMA.P_mo_458321.proof
