import OMAStatements.S_mo_403372

namespace OMA.P_mo_403372

private lemma proof (p q : ℕ) [NeZero p] [NeZero q] (hpq : p.Coprime q)
    (a b : ZMod p) (c d : ZMod q) (hab : a ≠ b) (hcd : c ≠ d) :
    (OMA.S_mo_403372.survivors p q hpq a b c d).card = (p - 2) * (q - 2) := by
  let S1 : Finset (ZMod p) := Finset.univ \ {a, b}
  let S2 : Finset (ZMod q) := Finset.univ \ {c, d}
  have heq : (OMA.S_mo_403372.survivors p q hpq a b c d).card = (S1 ×ˢ S2).card := by
    apply Finset.card_bij (fun x _ => (ZMod.chineseRemainder hpq x))
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_product, S1, S2, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
    · intro x1 _ x2 _ h
      exact (ZMod.chineseRemainder hpq).injective h
    · intro r hr
      simp only [Finset.mem_product, S1, S2, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      let x := (ZMod.chineseRemainder hpq).symm r
      refine ⟨x, ?_, (ZMod.chineseRemainder hpq).apply_symm_apply r⟩
      unfold OMA.S_mo_403372.survivors
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hx : ZMod.chineseRemainder hpq x = r := (ZMod.chineseRemainder hpq).apply_symm_apply r
      rw [hx]
      exact ⟨hr.1.1, hr.1.2, hr.2.1, hr.2.2⟩
  rw [heq, Finset.card_product]
  have hc1 : S1.card = p - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_pair hab]
    simp [ZMod.card]
  have hc2 : S2.card = q - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_pair hcd]
    simp [ZMod.card]
  rw [hc1, hc2]

end OMA.P_mo_403372

theorem OMA.solution : type_of% @OMA.S_mo_403372.main :=
  OMA.P_mo_403372.proof
