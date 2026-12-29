import OMAStatements.S_mo_186534

namespace OMA.P_mo_186534

open Set MeasureTheory OMA.S_mo_186534

private lemma proof : ∀ (L : ℝ) (h₂ : 2 < L) (h₃ : L < 3),
    eligible L = Ico 0 (L - 2) ∪ Ioc 1 (L - 1) ∧
    (volume (eligible L)).toReal / (L - 1) = 2 * (L - 2) / (L - 1) := by
  intro L h₂ h₃
  have hset : eligible L = Ico 0 (L - 2) ∪ Ioc 1 (L - 1) := by
    ext x
    simp only [eligible, mem_setOf_eq, mem_Icc, mem_union, mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨⟨hx0, hxL⟩, y, ⟨hy0, hyL⟩, hlt | hlt⟩
      · right; exact ⟨by linarith, hxL⟩
      · left; exact ⟨hx0, by linarith⟩
    · rintro (⟨hx0, hx2⟩ | ⟨hx1, hxL⟩)
      · exact ⟨⟨hx0, by linarith⟩, L - 1, ⟨by linarith, le_rfl⟩, Or.inr (by linarith)⟩
      · exact ⟨⟨by linarith, hxL⟩, 0, ⟨le_rfl, by linarith⟩, Or.inl (by linarith)⟩
  refine ⟨hset, ?_⟩
  rw [hset]
  have hdisj : Disjoint (Ico (0 : ℝ) (L - 2)) (Ioc 1 (L - 1)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  rw [measure_union hdisj measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc]
  have h1 : (L - 2) - 0 = L - 2 := by ring
  have h2 : (L - 1) - 1 = L - 2 := by ring
  rw [h1, h2]
  have hnn : 0 ≤ L - 2 := by linarith
  rw [← ENNReal.ofReal_add hnn hnn, ENNReal.toReal_ofReal (by linarith)]
  ring

end OMA.P_mo_186534

theorem OMA.solution : type_of% @OMA.S_mo_186534.main :=
  OMA.P_mo_186534.proof
