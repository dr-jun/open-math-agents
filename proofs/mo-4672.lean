import OMAStatements.S_mo_4672

namespace OMA.P_mo_4672

private lemma proof (p : Polynomial ℝ) (a : ℝ) (hdeg : 0 < p.natDegree) :
    Set.ncard {x : ℝ | |p.eval x| = a} ≤ 2 * p.natDegree := by
  have hp1_ne : p - Polynomial.C a ≠ 0 := by
    intro h
    have heq : p = Polynomial.C a := sub_eq_zero.mp h
    rw [heq, Polynomial.natDegree_C] at hdeg
    omega
  have hp2_ne : p + Polynomial.C a ≠ 0 := by
    intro h
    have heq : p = -Polynomial.C a := eq_neg_of_add_eq_zero_left h
    rw [heq, Polynomial.natDegree_neg, Polynomial.natDegree_C] at hdeg
    omega
  let S1 : Finset ℝ := (p - Polynomial.C a).roots.toFinset
  let S2 : Finset ℝ := (p + Polynomial.C a).roots.toFinset
  have hsub : {x : ℝ | |p.eval x| = a} ⊆ ((S1 ∪ S2 : Finset ℝ) : Set ℝ) := by
    intro x hx
    change |p.eval x| = a at hx
    rcases eq_or_eq_neg_of_abs_eq hx with h | h
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hp1_ne).mpr (by simp [Polynomial.IsRoot, h]))))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hp2_ne).mpr (by simp [Polynomial.IsRoot, h]))))
  calc Set.ncard {x : ℝ | |p.eval x| = a}
      ≤ Set.ncard ((S1 ∪ S2 : Finset ℝ) : Set ℝ) := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (S1 ∪ S2).card := Set.ncard_coe_finset _
    _ ≤ S1.card + S2.card := Finset.card_union_le _ _
    _ ≤ (p - Polynomial.C a).roots.card + (p + Polynomial.C a).roots.card :=
        Nat.add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
    _ ≤ (p - Polynomial.C a).natDegree + (p + Polynomial.C a).natDegree :=
        Nat.add_le_add (Polynomial.card_roots' _) (Polynomial.card_roots' _)
    _ ≤ p.natDegree + p.natDegree := by
        have h1 : (p - Polynomial.C a).natDegree ≤ p.natDegree := by
          calc (p - Polynomial.C a).natDegree ≤ max p.natDegree (Polynomial.C a).natDegree := Polynomial.natDegree_sub_le _ _
            _ = p.natDegree := by simp
        have h2 : (p + Polynomial.C a).natDegree ≤ p.natDegree := by
          calc (p + Polynomial.C a).natDegree ≤ max p.natDegree (Polynomial.C a).natDegree := Polynomial.natDegree_add_le _ _
            _ = p.natDegree := by simp
        exact Nat.add_le_add h1 h2
    _ = 2 * p.natDegree := by omega

end OMA.P_mo_4672

theorem OMA.solution : type_of% @OMA.S_mo_4672.main :=
  OMA.P_mo_4672.proof
