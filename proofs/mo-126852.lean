import OMAStatements.S_mo_126852

namespace OMA.P_mo_126852

private lemma proof (x y : ℚ) :
    (-2 * y - 1) ^ 5 + (x + y / 3 - 1) ^ 5 - (y / 3 - 1) ^ 5 - (x - 2 * y - 1) ^ 5 =
      (-35 / 81) * y * (-3 * x + 5 * y + 6) * x *
        (9 * x ^ 2 - 15 * x * y + 37 * y ^ 2 - 18 * x + 30 * y + 18) := by
  ring

end OMA.P_mo_126852

theorem OMA.solution : type_of% @OMA.S_mo_126852.main :=
  OMA.P_mo_126852.proof
