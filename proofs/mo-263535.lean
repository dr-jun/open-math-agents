import OMAStatements.S_mo_263535

namespace OMA.P_mo_263535

private lemma even_card (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = 3) : Even n := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hreg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  exact ⟨G.edgeFinset.card - n, by omega⟩

end OMA.P_mo_263535

theorem OMA.solution : type_of% @OMA.S_mo_263535.main :=
  fun n G _ h => OMA.P_mo_263535.even_card n G h
