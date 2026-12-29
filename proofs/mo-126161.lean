import OMAStatements.S_mo_126161

namespace OMA.P_mo_126161

private lemma proof (m n : ℕ) :
    ∃ points : Finset (ℕ × ℕ), points.card = m * n ∧
    ∀ z ∈ points, 0 < z.1 ∧ 0 < z.2 ∧
      (2 * n + 1) * z.1 + (2 * m + 1) * z.2 < (2 * m + 1) * (2 * n + 1) := by
  refine ⟨Finset.Icc 1 m ×ˢ Finset.Icc 1 n, ?_, ?_⟩
  · simp [Finset.card_product]
  · intro z hz
    rcases Finset.mem_product.mp hz with ⟨hz1, hz2⟩
    rcases Finset.mem_Icc.mp hz1 with ⟨h1l, h1r⟩
    rcases Finset.mem_Icc.mp hz2 with ⟨h2l, h2r⟩
    exact ⟨by omega, by omega, by nlinarith⟩

end OMA.P_mo_126161

theorem OMA.solution : type_of% @OMA.S_mo_126161.main :=
  OMA.P_mo_126161.proof
