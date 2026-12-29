import OMAStatements.S_mo_330509

namespace OMA.P_mo_330509

private lemma proof (n : ℕ) (G : SimpleGraph (Fin n))
    (hreg : ∀ v, OMA.S_mo_330509.vertexDegree G v = 1) :
    2 * OMA.S_mo_330509.edgeCount G = n := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, G.degree v = 1 := fun v => by simpa [OMA.S_mo_330509.vertexDegree] using hreg v
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  simpa [OMA.S_mo_330509.edgeCount] using hsum.symm

end OMA.P_mo_330509

theorem OMA.solution : type_of% @OMA.S_mo_330509.main :=
  OMA.P_mo_330509.proof
