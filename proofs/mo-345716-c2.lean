import OMAStatements.S_mo_345716_c2

namespace OMA.P_mo_345716_c2

open MvPolynomial Finset OMA.S_mo_345716_c2

private lemma exists_sq_add_sq {p : ℕ} (hp : p.Prime) (t : ZMod p) :
    ∃ u v : ZMod p, u ^ 2 + v ^ 2 = t := by
  have : Fact p.Prime := ⟨hp⟩
  let S : Finset (ZMod p) := univ.image (fun u => u ^ 2)
  have h0S : (0 : ZMod p) ∈ S := mem_image.mpr ⟨0, mem_univ _, by simp⟩
  have hfib_le : ∀ y ∈ S, (univ.filter fun u : ZMod p => u ^ 2 = y).card ≤ 2 := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hy
    refine (card_le_card (s := univ.filter fun u : ZMod p => u ^ 2 = a ^ 2) (t := {a, -a}) ?_).trans
      card_le_two
    intro u hu
    have hsq : (u - a) * (u + a) = 0 := by linear_combination (mem_filter.mp hu).2
    rcases mul_eq_zero.mp hsq with h | h
    · exact mem_insert.mpr (Or.inl (sub_eq_zero.mp h))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (eq_neg_of_add_eq_zero_left h)))
  have hfib0 : (univ.filter fun u : ZMod p => u ^ 2 = 0).card ≤ 1 := by
    refine (card_le_card (t := {0}) ?_).trans (by simp)
    intro u hu
    exact mem_singleton.mpr (eq_zero_of_pow_eq_zero (mem_filter.mp hu).2)
  have hsum : Fintype.card (ZMod p) ≤ 2 * S.card - 1 := by
    have hpart : Fintype.card (ZMod p) =
        ∑ y ∈ S, (univ.filter fun u : ZMod p => u ^ 2 = y).card := by
      simpa using Finset.card_eq_sum_card_image (fun u : ZMod p => u ^ 2) univ
    rw [hpart, ← Finset.add_sum_erase _ _ h0S]
    have hrest : ∑ y ∈ S.erase 0, (univ.filter fun u : ZMod p => u ^ 2 = y).card ≤
        2 * (S.erase 0).card := by
      calc ∑ y ∈ S.erase 0, (univ.filter fun u : ZMod p => u ^ 2 = y).card
          ≤ ∑ _y ∈ S.erase 0, 2 := sum_le_sum fun y hy => hfib_le y (mem_of_mem_erase hy)
        _ = 2 * (S.erase 0).card := by simp [mul_comm]
    have hcard_er : (S.erase 0).card = S.card - 1 := card_erase_of_mem h0S
    have hpos : 1 ≤ S.card := card_pos.mpr ⟨0, h0S⟩
    omega
  let T : Finset (ZMod p) := S.image (fun w => t - w)
  have hTcard : T.card = S.card :=
    card_image_of_injective S fun _ _ h => by linear_combination -h
  have hndisj : ¬ Disjoint S T := by
    intro hd
    have hle : (S ∪ T).card ≤ Fintype.card (ZMod p) := card_le_univ _
    rw [card_union_of_disjoint hd, hTcard] at hle
    have hpos : 1 ≤ S.card := card_pos.mpr ⟨0, h0S⟩
    omega
  obtain ⟨w, hwS, hwT⟩ := not_disjoint_iff.mp hndisj
  obtain ⟨u, _, rfl⟩ := mem_image.mp hwS
  obtain ⟨w', hw'S, hw'⟩ := mem_image.mp hwT
  obtain ⟨v, _, rfl⟩ := mem_image.mp hw'S
  exact ⟨u, v, by linear_combination -hw'⟩

private lemma ai_eq_zero {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {c : ZMod p} {a : Fin d → ZMod p} {a₀ : ZMod p}
    (himp : ∀ x : Fin d → ZMod p, eval x (M c) = 0 → eval x (L a a₀) = 0)
    (x : Fin d → ZMod p) (i : Fin d) (hx : ∑ j, x j ^ 2 = c) (hxi : x i ≠ 0) :
    a i = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by decide) h
    have := hp.two_le
    omega
  let x' : Fin d → ZMod p := Function.update x i (-x i)
  have hx' : ∑ j, x' j ^ 2 = c := by
    rw [← hx]
    exact sum_congr rfl fun j _ => by by_cases hj : j = i <;> simp [x', hj]
  have h1 : eval x (L a a₀) = 0 := himp x (by simp [M, hx])
  have h2' : eval x' (L a a₀) = 0 := himp x' (by simp [M, hx'])
  have hdiff : ∑ j, (a j * x j - a j * x' j) = 0 := by
    have : eval x (L a a₀) - eval x' (L a a₀) = 0 := by rw [h1, h2', sub_self]
    simpa [L, sum_sub_distrib] using this
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [x', hj]) (by simp)] at hdiff
  have hmul : 2 * a i * x i = 0 := by
    simp only [x', Function.update_self] at hdiff
    linear_combination hdiff
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hxi)).resolve_left h2

private lemma false_of_a_zero {p d : ℕ} {c : ZMod p} {a : Fin d → ZMod p} {a₀ : ZMod p}
    (hL : L a a₀ ≠ 0)
    (himp : ∀ x : Fin d → ZMod p, eval x (M c) = 0 → eval x (L a a₀) = 0)
    (ha : ∀ i, a i = 0) (x : Fin d → ZMod p) (hx : ∑ j, x j ^ 2 = c) : False := by
  have ha0 : a₀ = 0 := by simpa [L, ha] using himp x (by simp [M, hx])
  exact hL (by simp [L, ha, ha0])

theorem main_proof : ∀ p d : ℕ, p.Prime → p ≠ 2 → 2 ≤ d →
    ∀ (c : ZMod p) (a : Fin d → ZMod p) (a₀ : ZMod p), L a a₀ ≠ 0 →
      ((∀ x : Fin d → ZMod p, eval x (M c) = 0 → eval x (L a a₀) = 0) ↔
        d = 2 ∧ c = 0 ∧ p % 4 = 3 ∧ a₀ = 0) := by
  intro p d hp hp2 hd c a a₀ hL
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro himp
    by_cases hd3 : 3 ≤ d
    · exfalso
      have ha : ∀ i : Fin d, a i = 0 := by
        intro i
        let j : Fin d := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        let k : Fin d := if i.val ≤ 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
        have hji : j ≠ i := by
          intro h; apply_fun Fin.val at h; dsimp [j] at h; split_ifs at h <;> dsimp at h <;> omega
        have hki : k ≠ i := by
          intro h; apply_fun Fin.val at h; dsimp [k] at h; split_ifs at h <;> dsimp at h <;> omega
        have hkj : k ≠ j := by
          intro h; apply_fun Fin.val at h; dsimp [j, k] at h; split_ifs at h <;> dsimp at h <;> omega
        obtain ⟨u, v, huv⟩ := exists_sq_add_sq hp (c - 1)
        let x : Fin d → ZMod p := fun m =>
          if m = i then 1 else if m = j then u else if m = k then v else 0
        have hx : ∑ m, x m ^ 2 = c := by
          rw [← Finset.sum_subset (subset_univ ({i, j, k} : Finset (Fin d)))
            (fun m _ hm => by
              simp only [mem_insert, mem_singleton, not_or] at hm
              simp [x, hm.1, hm.2.1, hm.2.2])]
          simp only [mem_insert, mem_singleton, hji.symm, hki.symm, hkj.symm, or_self,
            not_false_eq_true, sum_insert, sum_singleton, x, ↓reduceIte, hji, hki, hkj]
          linear_combination huv
        exact ai_eq_zero hp hp2 himp x i hx (by simp [x])
      obtain ⟨u, v, huv⟩ := exists_sq_add_sq hp c
      let i0 : Fin d := ⟨0, by omega⟩
      let i1 : Fin d := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by intro h; apply_fun Fin.val at h; dsimp [i0, i1] at h; omega
      let x : Fin d → ZMod p := fun m => if m = i0 then u else if m = i1 then v else 0
      have hx : ∑ m, x m ^ 2 = c := by
        rw [← Finset.sum_subset (subset_univ ({i0, i1} : Finset (Fin d)))
          (fun m _ hm => by
            simp only [mem_insert, mem_singleton, not_or] at hm
            simp [x, hm.1, hm.2])]
        simp only [mem_singleton, h01, not_false_eq_true, sum_insert, sum_singleton,
          x, ↓reduceIte, h01.symm]
        exact huv
      exact false_of_a_zero hL himp ha x hx
    · have hd2 : d = 2 := by omega
      subst hd2
      by_cases hc : c = 0
      · subst hc
        have ha0 : a₀ = 0 := by simpa [L] using himp ![0, 0] (by simp [M])
        have hp4 : p % 4 = 3 := by
          by_contra hne
          obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr hne
          have hr_ne : r ≠ 0 := by intro h; rw [h] at hr; norm_num at hr
          have hx : ∑ j : Fin 2, (![1, r] j) ^ 2 = 0 := by
            simp [Fin.sum_univ_two]; linear_combination -hr
          have ha : ∀ i : Fin 2, a i = 0 := by
            intro i
            fin_cases i
            · exact ai_eq_zero hp hp2 himp ![1, r] 0 hx (by simp)
            · exact ai_eq_zero hp hp2 himp ![1, r] 1 hx (by simp [hr_ne])
          exact false_of_a_zero hL himp ha ![1, r] hx
        exact ⟨rfl, rfl, hp4, ha0⟩
      · exfalso
        obtain ⟨u, v, huv⟩ := exists_sq_add_sq hp c
        have hx1 : ∑ j : Fin 2, (![u, v] j) ^ 2 = c := by simpa [Fin.sum_univ_two] using huv
        have hx2 : ∑ j : Fin 2, (![v, u] j) ^ 2 = c := by
          simp [Fin.sum_univ_two]; linear_combination huv
        have hnz : u ≠ 0 ∨ v ≠ 0 := by
          by_contra h; push Not at h; exact hc (by rw [← huv, h.1, h.2]; simp)
        have ha : ∀ i : Fin 2, a i = 0 := by
          intro i
          rcases hnz with hu | hv
          · fin_cases i
            · exact ai_eq_zero hp hp2 himp ![u, v] 0 hx1 (by simp [hu])
            · exact ai_eq_zero hp hp2 himp ![v, u] 1 hx2 (by simp [hu])
          · fin_cases i
            · exact ai_eq_zero hp hp2 himp ![v, u] 0 hx2 (by simp [hv])
            · exact ai_eq_zero hp hp2 himp ![u, v] 1 hx1 (by simp [hv])
        exact false_of_a_zero hL himp ha ![u, v] hx1
  · rintro ⟨rfl, rfl, hp4, rfl⟩ x hx
    have hsum : x 0 ^ 2 + x 1 ^ 2 = 0 := by simpa [M, Fin.sum_univ_two] using hx
    have hx1 : x 1 = 0 := by
      by_contra h1
      have hex : IsSquare (-1 : ZMod p) := ⟨x 0 / x 1, by
        field_simp [h1]
        linear_combination -hsum⟩
      exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hex hp4
    have hx0 : x 0 = 0 := by rw [hx1] at hsum; simpa using hsum
    simp [L, Fin.sum_univ_two, hx0, hx1]

end OMA.P_mo_345716_c2

theorem OMA.solution : type_of% @OMA.S_mo_345716_c2.main :=
  OMA.P_mo_345716_c2.main_proof
