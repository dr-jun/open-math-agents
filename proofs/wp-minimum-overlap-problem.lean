import OMAStatements.S_wp_minimum_overlap_problem

namespace OMA.P_wp_minimum_overlap_problem

private lemma proof :
    (∃ A ∈ OMA.S_wp_minimum_overlap_problem.halves,
      ∀ k : Fin 15, OMA.S_wp_minimum_overlap_problem.overlap A k ≤ 2) ∧
    (∀ A ∈ OMA.S_wp_minimum_overlap_problem.halves,
      ∃ k : Fin 15, 2 ≤ OMA.S_wp_minimum_overlap_problem.overlap A k) := by
  constructor
  · refine ⟨{0, 1, 3, 7}, ?_, ?_⟩
    · decide
    · intro k; fin_cases k <;> decide
  · intro A hA
    have hcardA : A.card = 4 := (Finset.mem_powersetCard.mp hA).2
    have hcardAc : (Finset.univ \ A).card = 4 := by
      rw [Finset.card_sdiff, Finset.inter_univ, hcardA]; decide
    let f : Fin 8 × Fin 8 → Fin 15 := fun p =>
      ⟨((p.1.val : ℤ) - (p.2.val : ℤ) + 7).toNat, by omega⟩
    have hlt : (Finset.univ : Finset (Fin 15)).card < (A ×ˢ (Finset.univ \ A)).card := by
      rw [Finset.card_product, hcardA, hcardAc]
      decide
    obtain ⟨k, _, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := f) (s := A ×ˢ (Finset.univ \ A)) (t := (Finset.univ : Finset (Fin 15)))
      (n := 1) (fun _ _ => Finset.mem_univ _) (by simpa using hlt)
    refine ⟨k, ?_⟩
    unfold OMA.S_wp_minimum_overlap_problem.overlap
    have heq : (A ×ˢ (Finset.univ \ A)).filter (fun p => (p.1.val : ℤ) - (p.2.val : ℤ) + 7 = k.val) =
        (A ×ˢ (Finset.univ \ A)).filter (fun p => f p = k) := by
      ext p
      simp only [Finset.mem_filter, f, Fin.ext_iff]
      constructor
      · rintro ⟨hp, h⟩; exact ⟨hp, by omega⟩
      · rintro ⟨hp, h⟩; exact ⟨hp, by omega⟩
    rw [heq]
    omega

end OMA.P_wp_minimum_overlap_problem

theorem OMA.solution : type_of% @OMA.S_wp_minimum_overlap_problem.main :=
  OMA.P_wp_minimum_overlap_problem.proof
