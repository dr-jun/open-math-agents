import OMAStatements.S_mo_206211

namespace OMA.P_mo_206211

private lemma proof :
    (∀ a b c d e f : ZMod 2, (a ≠ 0 ∨ b ≠ 0) →
      a * c + b * d = 0 → a * e + b * f = 0 → c * f - d * e = 0) ∧
    ((1 : ZMod 2) * 1 + 1 * 1 = 0) := by
  decide

end OMA.P_mo_206211

theorem OMA.solution : type_of% @OMA.S_mo_206211.main :=
  OMA.P_mo_206211.proof
