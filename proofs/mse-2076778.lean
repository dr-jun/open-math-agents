import OMAStatements.S_mse_2076778

namespace OMA.P_mse_2076778

private lemma proof (x y : ℤ) :
    ∃! z : Fin 5 × ℤ × ℤ, OMA.S_mse_2076778.place z.1 z.2.1 z.2.2 = (x, y) := by
  have hd : ∀ (r : Fin 5) (i j : ℤ),
      OMA.S_mse_2076778.place r i j = (x, y) ↔
      (OMA.S_mse_2076778.cell r).1 + 2 * i - j = x ∧ (OMA.S_mse_2076778.cell r).2 + i + 2 * j = y := by
    intro r i j
    unfold OMA.S_mse_2076778.place
    simp only [Prod.mk.injEq]
  have hmod : (2 * x + y) % 5 = 0 ∨ (2 * x + y) % 5 = 1 ∨ (2 * x + y) % 5 = 2 ∨
      (2 * x + y) % 5 = 3 ∨ (2 * x + y) % 5 = 4 := by omega
  rcases hmod with h | h | h | h | h
  · refine ⟨(0, (2 * x + y) / 5, (2 * y - x) / 5), ?_, ?_⟩
    · dsimp only; rw [hd]; simp [OMA.S_mse_2076778.cell]; omega
    · rintro ⟨r, i, j⟩ hr; rw [hd] at hr; fin_cases r <;> simp [OMA.S_mse_2076778.cell] at hr ⊢ <;> omega
  · refine ⟨(3, (2 * x + y - 1) / 5, (2 * y - x - 2) / 5), ?_, ?_⟩
    · dsimp only; rw [hd]; simp [OMA.S_mse_2076778.cell]; omega
    · rintro ⟨r, i, j⟩ hr; rw [hd] at hr; fin_cases r <;> simp [OMA.S_mse_2076778.cell] at hr ⊢ <;> omega
  · refine ⟨(1, (2 * x + y - 2) / 5, (2 * y - x + 1) / 5), ?_, ?_⟩
    · dsimp only; rw [hd]; simp [OMA.S_mse_2076778.cell]; omega
    · rintro ⟨r, i, j⟩ hr; rw [hd] at hr; fin_cases r <;> simp [OMA.S_mse_2076778.cell] at hr ⊢ <;> omega
  · refine ⟨(4, (2 * x + y - 3) / 5, (2 * y - x - 1) / 5), ?_, ?_⟩
    · dsimp only; rw [hd]; simp [OMA.S_mse_2076778.cell]; omega
    · rintro ⟨r, i, j⟩ hr; rw [hd] at hr; fin_cases r <;> simp [OMA.S_mse_2076778.cell] at hr ⊢ <;> omega
  · refine ⟨(2, (2 * x + y - 4) / 5, (2 * y - x + 2) / 5), ?_, ?_⟩
    · dsimp only; rw [hd]; simp [OMA.S_mse_2076778.cell]; omega
    · rintro ⟨r, i, j⟩ hr; rw [hd] at hr; fin_cases r <;> simp [OMA.S_mse_2076778.cell] at hr ⊢ <;> omega

end OMA.P_mse_2076778

theorem OMA.solution : type_of% @OMA.S_mse_2076778.main :=
  OMA.P_mse_2076778.proof
