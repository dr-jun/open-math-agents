import OMAStatements.S_mo_435725

namespace OMA.P_mo_435725

private lemma edge_elim {V : Type} [Fintype V] (D : V → V → ℝ) (p : V → ℝ)
    (hp : ∀ x y, p x + p y ≤ D x y) (U : ℝ) (u v : V)
    (hgap : U - 2 * (∑ x, p x) < D u v - p u - p v)
    (σ : Equiv.Perm V) (hU : (∑ x, D x (σ x)) ≤ U) : σ u ≠ v := by
  intro huv
  have hsum_p : ∑ x : V, p (σ x) = ∑ x : V, p x :=
    Equiv.sum_comp σ p
  have hred : ∑ x : V, (D x (σ x) - p x - p (σ x)) = (∑ x : V, D x (σ x)) - 2 * ∑ x : V, p x := by
    simp only [Finset.sum_sub_distrib, hsum_p]
    ring
  have hsingle : D u (σ u) - p u - p (σ u) ≤ ∑ x : V, (D x (σ x) - p x - p (σ x)) :=
    Finset.single_le_sum (f := fun x => D x (σ x) - p x - p (σ x)) (fun x _ => by linarith [hp x (σ x)]) (Finset.mem_univ u)
  rw [huv, hred] at hsingle
  linarith

private lemma proof {V : Type} [Fintype V] (D : V → V → ℝ) (hD : ∀ x y, D x y = D y x)
    (p : V → ℝ) (hp : ∀ x y, p x + p y ≤ D x y) (U : ℝ) (u v : V)
    (hgap : U - 2 * (∑ x, p x) < D u v - p u - p v)
    (σ : Equiv.Perm V) (hU : (∑ x, D x (σ x)) ≤ U) : σ u ≠ v ∧ σ v ≠ u := by
  refine ⟨edge_elim D p hp U u v hgap σ hU, ?_⟩
  have hgap' : U - 2 * (∑ x, p x) < D v u - p v - p u := by rw [hD v u]; linarith
  exact edge_elim D p hp U v u hgap' σ hU

end OMA.P_mo_435725

theorem OMA.solution : type_of% @OMA.S_mo_435725.main :=
  @OMA.P_mo_435725.proof
