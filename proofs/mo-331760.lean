import OMAStatements.S_mo_331760

namespace OMA.P_mo_331760

private lemma proof :
    ∃ P Q : ℝ → ℝ,
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, P x ≠ 0 ∧ (P x - x) ^ 2 + 1 = x ^ 2 + 1) ∧
      (∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, Q x ≠ 0 ∧ (Q x - x) ^ 2 + 1 = x ^ 2 + 1 ∧
        x ^ 2 + 1 > (1 - x) ^ 2 + 1 ∧ P x = Q x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), Q x ≠ 1 ∧
        (Q x - x) ^ 2 + 1 = (1 - x) ^ 2 + 1 ∧
        x ^ 2 + 1 < (1 - x) ^ 2 + 1 ∧ P x ≠ Q x) ∧
      (Set.Ioo (1 / 2 : ℝ) 1).Infinite ∧
      Set.InjOn (fun x : ℝ => x ^ 2 + 1) (Set.Ioo (1 / 2 : ℝ) 1) := by
  refine ⟨fun x => 2 * x, fun x => if 1 / 2 < x then 2 * x else 2 * x - 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only
    exact ⟨by linarith [hx.1], by ring⟩
  · intro x hx
    dsimp only
    have hgt : 1 / 2 < x := hx.1
    rw [if_pos hgt]
    exact ⟨by linarith, by ring, by nlinarith [hx.1], rfl⟩
  · intro x hx
    dsimp only
    have hng : ¬ (1 / 2 : ℝ) < x := by linarith [hx.2]
    rw [if_neg hng]
    exact ⟨by linarith [hx.2], by ring, by nlinarith [hx.2], by linarith⟩
  · exact Set.Ioo_infinite (by norm_num)
  · intro a ha b hb heq
    have h : a ^ 2 = b ^ 2 := by linarith
    nlinarith [ha.1, hb.1]

end OMA.P_mo_331760

theorem OMA.solution : type_of% @OMA.S_mo_331760.main :=
  OMA.P_mo_331760.proof
