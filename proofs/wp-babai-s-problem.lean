import OMAStatements.S_wp_babai_s_problem

namespace OMA.P_wp_babai_s_problem

private lemma card_eq_two_or_zero_four (S : Finset (Fin 5)) (h0 : 0 ∉ S)
    (hs : OMA.S_wp_babai_s_problem.symmetric S) :
    S.card = (if (1 : Fin 5) ∈ S then 2 else 0) + (if (2 : Fin 5) ∈ S then 2 else 0) := by
  have h4 : (4 : Fin 5) ∈ S ↔ (1 : Fin 5) ∈ S := by
    have := hs 1; simp only [show -(1 : Fin 5) = 4 by decide] at this; exact this.symm
  have h3 : (3 : Fin 5) ∈ S ↔ (2 : Fin 5) ∈ S := by
    have := hs 2; simp only [show -(2 : Fin 5) = 3 by decide] at this; exact this.symm
  by_cases h1 : (1 : Fin 5) ∈ S <;> by_cases h2 : (2 : Fin 5) ∈ S
  · have : S = {1, 2, 3, 4} := by ext x; fin_cases x <;> simp_all
    rw [this]; decide
  · have : S = {1, 4} := by ext x; fin_cases x <;> simp_all
    rw [this]; decide
  · have : S = {2, 3} := by ext x; fin_cases x <;> simp_all
    rw [this]; decide
  · have : S = ∅ := by ext x; fin_cases x <;> simp_all
    rw [this]; decide

private lemma proof (S T : Finset (Fin 5)) (hS : 0 ∉ S) (hT : 0 ∉ T)
    (sS : OMA.S_wp_babai_s_problem.symmetric S) (sT : OMA.S_wp_babai_s_problem.symmetric T)
    (f : Fin 5 ≃ Fin 5) (hf : ∀ x y, y - x ∈ S ↔ f y - f x ∈ T) :
    ∃ u : Fin 5, u ≠ 0 ∧ ∀ x : Fin 5, x ∈ S ↔ u * x ∈ T := by
  have hcard : S.card = T.card := by
    apply Finset.card_bij (fun y _ => f y - f 0)
    · intro y hy; have := (hf 0 y).mp (by simpa using hy); exact this
    · intro y1 _ y2 _ heq; exact f.injective (by have := sub_left_inj.mp heq; exact this)
    · intro z hz
      refine ⟨f.symm (z + f 0), ?_, by simp⟩
      have := (hf 0 (f.symm (z + f 0))).mpr (by simpa using hz)
      simpa using this
  have hSc := card_eq_two_or_zero_four S hS sS
  have hTc := card_eq_two_or_zero_four T hT sT
  have h4S : (4 : Fin 5) ∈ S ↔ (1 : Fin 5) ∈ S := by
    have := sS 1; simp only [show -(1 : Fin 5) = 4 by decide] at this; exact this.symm
  have h3S : (3 : Fin 5) ∈ S ↔ (2 : Fin 5) ∈ S := by
    have := sS 2; simp only [show -(2 : Fin 5) = 3 by decide] at this; exact this.symm
  have h4T : (4 : Fin 5) ∈ T ↔ (1 : Fin 5) ∈ T := by
    have := sT 1; simp only [show -(1 : Fin 5) = 4 by decide] at this; exact this.symm
  have h3T : (3 : Fin 5) ∈ T ↔ (2 : Fin 5) ∈ T := by
    have := sT 2; simp only [show -(2 : Fin 5) = 3 by decide] at this; exact this.symm
  by_cases h1S : (1 : Fin 5) ∈ S <;> by_cases h2S : (2 : Fin 5) ∈ S <;>
  by_cases h1T : (1 : Fin 5) ∈ T <;> by_cases h2T : (2 : Fin 5) ∈ T
  all_goals try (exfalso; simp_all; done)
  · exact ⟨1, by decide, fun x => by fin_cases x <;> simp_all⟩
  · exact ⟨1, by decide, fun x => by fin_cases x <;> simp_all⟩
  · exact ⟨2, by decide, fun x => by fin_cases x <;> simp_all [show (2 : Fin 5) * 1 = 2 by decide, show (2 : Fin 5) * 2 = 4 by decide, show (2 : Fin 5) * 3 = 1 by decide, show (2 : Fin 5) * 4 = 3 by decide]⟩
  · exact ⟨2, by decide, fun x => by fin_cases x <;> simp_all [show (2 : Fin 5) * 1 = 2 by decide, show (2 : Fin 5) * 2 = 4 by decide, show (2 : Fin 5) * 3 = 1 by decide, show (2 : Fin 5) * 4 = 3 by decide]⟩
  · exact ⟨1, by decide, fun x => by fin_cases x <;> simp_all⟩
  · exact ⟨1, by decide, fun x => by fin_cases x <;> simp_all⟩

end OMA.P_wp_babai_s_problem

theorem OMA.solution : type_of% @OMA.S_wp_babai_s_problem.main :=
  OMA.P_wp_babai_s_problem.proof
