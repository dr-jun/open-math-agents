import OMAStatements.S_mo_438546

namespace OMA.P_mo_438546

private lemma proof (n d : ℕ) (M : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (a b x y : List (Fin n)) (ha : (a.map M).prod = 1) (hb : (b.map M).prod = 1) :
    ((a ++ b).map M).prod = 1 ∧ ((x ++ a ++ y).map M).prod = ((x ++ y).map M).prod := by
  simp [List.map_append, List.prod_append, ha, hb]

end OMA.P_mo_438546

theorem OMA.solution : type_of% @OMA.S_mo_438546.main :=
  OMA.P_mo_438546.proof
