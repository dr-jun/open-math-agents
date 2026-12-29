import OMAStatements.S_mo_194961

namespace OMA.P_mo_194961

private lemma card_eq : Fintype.card {x : Fin 2 → ZMod 2 // x 0 = 0} = 2 := by
  decide

end OMA.P_mo_194961

theorem OMA.solution : type_of% @OMA.S_mo_194961.main :=
  OMA.P_mo_194961.card_eq
