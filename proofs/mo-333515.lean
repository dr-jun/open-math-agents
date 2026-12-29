import OMAStatements.S_mo_333515

namespace OMA.P_mo_333515

private lemma proof (R : Type) [CommRing R] [IsDomain R] (φ : R ≃+* R) (x : R) :
    Irreducible x ↔ ∀ n : ℕ, Irreducible ((φ : R → R)^[n] x) := by
  constructor
  · intro hx n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (MulEquiv.irreducible_iff φ.toMulEquiv).mpr ih
  · intro h
    simpa using h 0

end OMA.P_mo_333515

theorem OMA.solution : type_of% @OMA.S_mo_333515.main :=
  fun R _ _ φ x => OMA.P_mo_333515.proof R φ x
