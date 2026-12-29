import OMAStatements.S_mo_164983

namespace OMA.P_mo_164983

private lemma proof : ∀ {G : Type*} [Group G] [Finite G] (h : Nat.card G = 4),
    (IsCyclic G ∨ IsKleinFour G) ∧ ¬(IsCyclic G ∧ IsKleinFour G) := by
  intro G _ _ h
  constructor
  · by_cases hcyc : IsCyclic G
    · exact Or.inl hcyc
    · right
      have hdiv2 : ∀ g : G, orderOf g ∣ 2 := by
        intro g
        have hdvd4 : orderOf g ∣ 4 := h ▸ orderOf_dvd_natCard g
        have hne4 : orderOf g ≠ 4 := fun h4 =>
          hcyc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨g, h4.trans h.symm⟩)
        have hpos : 0 < orderOf g := orderOf_pos g
        have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
        interval_cases orderOf g <;> omega
      have hsq : ∀ g : G, g ^ 2 = 1 := fun g => orderOf_dvd_iff_pow_eq_one.mp (hdiv2 g)
      have hexp_dvd : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hsq
      have hexp_pos : 0 < Monoid.exponent G := Nat.pos_of_dvd_of_pos hexp_dvd (by norm_num)
      have hne1 : Monoid.exponent G ≠ 1 := by
        intro h1
        have htriv : ∀ g : G, g = 1 := fun g => by
          have := Monoid.pow_exponent_eq_one g
          rwa [h1, pow_one] at this
        haveI : Unique G := ⟨⟨1⟩, htriv⟩
        have hcard1 : Nat.card G = 1 := Nat.card_unique
        omega
      have hexp2 : Monoid.exponent G = 2 := by
        have hle2 : Monoid.exponent G ≤ 2 := Nat.le_of_dvd (by norm_num) hexp_dvd
        omega
      exact ⟨h, hexp2⟩
  · rintro ⟨hcyc, hkf⟩
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
    have h4 : orderOf g = 4 := hg.trans h
    have hdvd2 : orderOf g ∣ 2 := by
      have hpow : g ^ 2 = 1 := by
        rw [← hkf.exponent_two]
        exact Monoid.pow_exponent_eq_one g
      exact orderOf_dvd_iff_pow_eq_one.mpr hpow
    have hle2 : orderOf g ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
    omega

end OMA.P_mo_164983

theorem OMA.solution : type_of% @OMA.S_mo_164983.main :=
  OMA.P_mo_164983.proof
