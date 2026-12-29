import OMAStatements.S_mo_291080

namespace OMA.P_mo_291080

private lemma proof : OMA.S_mo_291080.r 2 = 1 ∧ OMA.S_mo_291080.r 3 = 2 ∧
    OMA.S_mo_291080.r 6 = 5 ∧ Nat.Coprime 2 3 ∧
    OMA.S_mo_291080.r (2 * 3) ≠ OMA.S_mo_291080.r 2 * OMA.S_mo_291080.r 3 := by
  decide

end OMA.P_mo_291080

theorem OMA.solution : type_of% @OMA.S_mo_291080.main :=
  OMA.P_mo_291080.proof
