import OMAStatements.S_mo_239175

namespace OMA.P_mo_239175

open Polynomial

private lemma proof :
    ((X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℤ[X]) =
        (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X + 1)) ∧
    ((X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℕ[X]) = (X ^ 4 + X ^ 2 + 1) * (X + 1)) ∧
    ((X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℕ[X]) = (X ^ 3 + 1) * (X ^ 2 + X + 1)) ∧
    ((X ^ 4 + X ^ 2 + 1 : ℕ[X]) ≠ X ^ 3 + 1) := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro h
  have hev := congrArg (Polynomial.eval 1) h
  norm_num at hev

end OMA.P_mo_239175

theorem OMA.solution : type_of% @OMA.S_mo_239175.main :=
  OMA.P_mo_239175.proof
