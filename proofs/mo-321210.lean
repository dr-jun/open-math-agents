import OMAStatements.S_mo_321210

namespace OMA.P_mo_321210

private lemma proof (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ) :
    (A * B).charpoly = (B * A).charpoly :=
  Matrix.charpoly_mul_comm A B

end OMA.P_mo_321210

theorem OMA.solution : type_of% @OMA.S_mo_321210.main :=
  OMA.P_mo_321210.proof
