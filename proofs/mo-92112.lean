import OMAStatements.S_mo_92112

namespace OMA.P_mo_92112

private lemma proof (p : ℕ) (hp : Nat.Prime p) (x y s t : ZMod p)
    (hxy : x ≠ y) (hst : s = t) (h : s * x = t * y) : s = 0 ∧ t = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  subst hst
  have hz : s * (x - y) = 0 := by linear_combination h
  have hs : s = 0 := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hxy)
  exact ⟨hs, hs⟩

end OMA.P_mo_92112

theorem OMA.solution : type_of% @OMA.S_mo_92112.main :=
  OMA.P_mo_92112.proof
