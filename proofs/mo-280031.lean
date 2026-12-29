import OMAStatements.S_mo_280031

namespace OMA.P_mo_280031

private lemma proof :
    ∀ (n : ℕ), 2 ≤ n → ∀ (a : Fin n → ℤ),
      ∃ x : Fin n → ℤ,
        (∃ i, x i ≠ 0) ∧
        (∑ i : Fin n, a i * x i) = 0 ∧
        ∀ i, |x i| ≤ 1 + 2 * ∑ j : Fin n, |a j| := by
  intro n hn a
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := fun h => by
    have := congrArg Fin.val h; simp [i0, i1] at this
  have hsum_nn : 0 ≤ ∑ j : Fin n, |a j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hle_sum : ∀ k : Fin n, |a k| ≤ ∑ j : Fin n, |a j| := fun k =>
    Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ k)
  by_cases h0 : a i0 = 0
  · refine ⟨fun i => if i = i0 then 1 else 0, ⟨i0, by simp⟩, ?_, ?_⟩
    · simp [h0]
    · intro i
      by_cases hi : i = i0
      · simp [hi]; linarith
      · simp [hi]; linarith
  · refine ⟨fun i => if i = i0 then a i1 else if i = i1 then -a i0 else 0, ?_, ?_, ?_⟩
    · exact ⟨i1, by simp [hne.symm, h0]⟩
    · have hrew : ∑ i : Fin n, a i * (if i = i0 then a i1 else if i = i1 then -a i0 else 0) =
          ∑ i : Fin n, ((if i = i0 then a i0 * a i1 else 0) + (if i = i1 then -(a i1 * a i0) else 0)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi0 : i = i0
        · subst hi0; simp [hne]
        · by_cases hi1 : i = i1
          · subst hi1; simp [hi0]
          · simp [hi0, hi1]
      rw [hrew, Finset.sum_add_distrib]
      simp
      ring
    · intro i
      dsimp only
      by_cases hi0 : i = i0
      · rw [if_pos hi0]; linarith [hle_sum i1, hsum_nn]
      · by_cases hi1 : i = i1
        · rw [if_neg hi0, if_pos hi1, abs_neg]; linarith [hle_sum i0, hsum_nn]
        · rw [if_neg hi0, if_neg hi1, abs_zero]; linarith [hsum_nn]

end OMA.P_mo_280031

theorem OMA.solution : type_of% @OMA.S_mo_280031.main :=
  OMA.P_mo_280031.proof
