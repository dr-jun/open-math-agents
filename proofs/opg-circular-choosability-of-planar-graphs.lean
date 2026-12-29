import OMAStatements.S_opg_circular_choosability_of_planar_graphs

namespace OMA.P_opg_circular_choosability_of_planar_graphs

private lemma proof :
    (∀ (p : ℕ) (L : Fin 4 → Finset (Fin p)), (∀ v, 4 ≤ (L v).card) →
      ∃ c : Fin 4 → Fin p, (∀ v, c v ∈ L v) ∧ Function.Injective c) ∧
    ¬ ∃ c : Fin 4 → Fin 3, Function.Injective c := by
  constructor
  · intro p L hL
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by linarith [hL 0] : 0 < (L 0).card)
    have h1 : 0 < (L 1 \ {a0}).card := by
      have := Finset.card_le_card_sdiff_add_card (s := L 1) (t := {a0})
      simp only [Finset.card_singleton] at this
      have := hL 1; omega
    obtain ⟨a1, ha1⟩ := Finset.card_pos.mp h1
    have h1m : a1 ∈ L 1 := (Finset.mem_sdiff.mp ha1).1
    have h10 : a1 ≠ a0 := by simpa using (Finset.mem_sdiff.mp ha1).2
    have h2 : 0 < (L 2 \ {a0, a1}).card := by
      have := Finset.card_le_card_sdiff_add_card (s := L 2) (t := {a0, a1})
      have hc : ({a0, a1} : Finset (Fin p)).card ≤ 2 := Finset.card_le_two
      have := hL 2; omega
    obtain ⟨a2, ha2⟩ := Finset.card_pos.mp h2
    have h2m : a2 ∈ L 2 := (Finset.mem_sdiff.mp ha2).1
    have h2n := (Finset.mem_sdiff.mp ha2).2
    have h20 : a2 ≠ a0 := fun h => h2n (by simp [h])
    have h21 : a2 ≠ a1 := fun h => h2n (by simp [h])
    have h3 : 0 < (L 3 \ {a0, a1, a2}).card := by
      have := Finset.card_le_card_sdiff_add_card (s := L 3) (t := {a0, a1, a2})
      have hc : ({a0, a1, a2} : Finset (Fin p)).card ≤ 3 := Finset.card_le_three
      have := hL 3; omega
    obtain ⟨a3, ha3⟩ := Finset.card_pos.mp h3
    have h3m : a3 ∈ L 3 := (Finset.mem_sdiff.mp ha3).1
    have h3n := (Finset.mem_sdiff.mp ha3).2
    have h30 : a3 ≠ a0 := fun h => h3n (by simp [h])
    have h31 : a3 ≠ a1 := fun h => h3n (by simp [h])
    have h32 : a3 ≠ a2 := fun h => h3n (by simp [h])
    refine ⟨![a0, a1, a2, a3], ?_, ?_⟩
    · intro v; fin_cases v <;> simpa
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨c, hc⟩
    have := Fintype.card_le_of_injective c hc
    norm_num at this

end OMA.P_opg_circular_choosability_of_planar_graphs

theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main :=
  OMA.P_opg_circular_choosability_of_planar_graphs.proof
