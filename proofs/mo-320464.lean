import OMAStatements.S_mo_320464

namespace OMA.P_mo_320464

private lemma card_roots_le (p : Polynomial ℤ) (a b : ℤ) (hp : Irreducible p) :
    ((Finset.Icc a b).filter fun x => p.eval x = 0).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  have hpx : p.eval x = 0 := (Finset.mem_filter.mp hx).2
  have hpy : p.eval y = 0 := (Finset.mem_filter.mp hy).2
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hpx
  rcases hp.isUnit_or_isUnit hq with h1 | hq1
  · exfalso
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit h1
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    omega
  · have hqy : q.eval y ≠ 0 := (hq1.map (Polynomial.evalRingHom y)).ne_zero
    have hmul : (y - x) * q.eval y = 0 := by
      have := congr_arg (Polynomial.eval y) hq
      simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hpy] using this.symm
    rcases mul_eq_zero.mp hmul with h | h
    · omega
    · exact absurd h hqy

end OMA.P_mo_320464

theorem OMA.solution : type_of% @OMA.S_mo_320464.main :=
  OMA.P_mo_320464.card_roots_le
