import OMAStatements.S_mo_77804_c2

namespace OMA.P_mo_77804_c2

open OMA.S_mo_77804_c2

private lemma add_mod_val {N a s : ℕ} (ha : a < N) (hs : s < N) :
    (a + s) % N = if a + s < N then a + s else a + s - N := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma sum_degree {N : ℕ} (E : Finset (Fin N × Fin N)) :
    ∑ v : Fin N, degree E v = 2 * E.card := by
  have h1 : ∑ v : Fin N, (E.filter (fun e => e.1 = v)).card = E.card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (s := E) (t := Finset.univ)
      (f := Prod.fst) (fun _ _ => Finset.mem_univ _)).symm
  have h2 : ∑ v : Fin N, (E.filter (fun e => e.2 = v)).card = E.card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (s := E) (t := Finset.univ)
      (f := Prod.snd) (fun _ _ => Finset.mem_univ _)).symm
  simp only [degree, Finset.sum_add_distrib, h1, h2]
  omega

private lemma card_le_choose_two {N : ℕ} {E : Finset (Fin N × Fin N)} (hacyc : IsAcyclic E) :
    E.card ≤ N * (N - 1) / 2 := by
  let f : Fin N × Fin N → Finset (Fin N) := fun e => {e.1, e.2}
  have hne : ∀ e ∈ E, e.1 ≠ e.2 := by
    rintro ⟨a, b⟩ he h
    dsimp only at h
    exact hacyc a (Relation.TransGen.single (h ▸ he))
  have hmaps : Set.MapsTo f E ((Finset.univ : Finset (Fin N)).powersetCard 2) := by
    intro e he
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and, f]
    exact Finset.card_pair (hne e he)
  have hinj : Set.InjOn f E := by
    intro e₁ he₁ e₂ he₂ heq
    have hmem₁ : e₁.1 ∈ f e₂ := heq ▸ Finset.mem_insert_self _ _
    have hmem₂ : e₁.2 ∈ f e₂ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmem₁ hmem₂
    rcases hmem₁ with h1 | h1 <;> rcases hmem₂ with h2 | h2
    · exact absurd (h1.trans h2.symm) (hne e₁ he₁)
    · exact Prod.ext h1 h2
    · exfalso
      have h' : (e₂.2, e₂.1) ∈ E := by rwa [← h1, ← h2]
      exact hacyc e₂.1 (Relation.TransGen.tail (Relation.TransGen.single he₂) h')
    · exact absurd (h1.trans h2.symm) (hne e₁ he₁)
  calc E.card
      ≤ ((Finset.univ : Finset (Fin N)).powersetCard 2).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = N.choose 2 := by simp [Finset.card_powersetCard]
    _ = N * (N - 1) / 2 := Nat.choose_two_right N

private lemma isAcyclic_of_lt {N : ℕ} {E : Finset (Fin N × Fin N)}
    (hlt : ∀ e ∈ E, e.1.val < e.2.val) : IsAcyclic E := by
  intro v hv
  have hmono : ∀ {a b : Fin N}, Relation.TransGen (fun x y => (x, y) ∈ E) a b → a.val < b.val := by
    intro a b h
    induction h with
    | single hab => exact hlt _ hab
    | tail _ hbc ih => exact lt_trans ih (hlt _ hbc)
  exact lt_irrefl _ (hmono hv)

private lemma degree_eq_card_or {N : ℕ} {E : Finset (Fin N × Fin N)}
    (hlt : ∀ e ∈ E, e.1.val < e.2.val) (v : Fin N) :
    degree E v = (E.filter (fun e => e.1 = v ∨ e.2 = v)).card := by
  rw [degree, ← Finset.card_union_of_disjoint, ← Finset.filter_or]
  rw [Finset.disjoint_filter]
  intro e he h1 h2
  have := hlt e he
  rw [h1, h2] at this
  exact lt_irrefl _ this

private lemma degree_union_le {N : ℕ} (E₁ E₂ : Finset (Fin N × Fin N)) (v : Fin N) :
    degree (E₁ ∪ E₂) v ≤ degree E₁ v + degree E₂ v := by
  have h1 : ((E₁ ∪ E₂).filter (fun e => e.1 = v)).card ≤
      (E₁.filter (fun e => e.1 = v)).card + (E₂.filter (fun e => e.1 = v)).card := by
    rw [Finset.filter_union]; exact Finset.card_union_le _ _
  have h2 : ((E₁ ∪ E₂).filter (fun e => e.2 = v)).card ≤
      (E₁.filter (fun e => e.2 = v)).card + (E₂.filter (fun e => e.2 = v)).card := by
    rw [Finset.filter_union]; exact Finset.card_union_le _ _
  simp only [degree]; omega

private def orient {N : ℕ} (a b : Fin N) : Fin N × Fin N :=
  if a.val < b.val then (a, b) else (b, a)

private lemma orient_lt {N : ℕ} {a b : Fin N} (h : a ≠ b) :
    (orient a b).1.val < (orient a b).2.val := by
  unfold orient
  split_ifs with hlt
  · exact hlt
  · simp only []
    have : a.val ≠ b.val := fun he => h (Fin.ext he)
    omega

private lemma orient_eq_iff {N : ℕ} {a b c d : Fin N} :
    orient a b = orient c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold orient
  split_ifs with h1 h2 <;> simp only [Prod.mk.injEq]
  · constructor
    · intro h; exact Or.inl h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · omega
  · constructor
    · intro h; exact Or.inr h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · omega
      · exact ⟨rfl, rfl⟩
  · constructor
    · intro h; exact Or.inr ⟨h.2, h.1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · omega
      · exact ⟨rfl, rfl⟩
  · constructor
    · intro h; exact Or.inl ⟨h.2, h.1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · have : a.val = b.val := by omega
        have hab : a = b := Fin.ext this
        exact ⟨hab.symm, hab⟩

private lemma exists_witness (N k : ℕ) (hk : 1 ≤ k) :
    ∃ E : Finset (Fin N × Fin N),
      IsAcyclic E ∧ (∀ v : Fin N, degree E v < k) ∧
      E.card = min (N * (N - 1) / 2) (N * (k - 1) / 2) := by
  by_cases hN : N = 0
  · subst hN
    exact ⟨∅, fun v => v.elim0, fun v => v.elim0, by simp⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  let d := min (N - 1) (k - 1)
  let r := d / 2
  have hd_le_N : d ≤ N - 1 := min_le_left _ _
  have hd_le_k : d ≤ k - 1 := min_le_right _ _
  have h2r_le_d : 2 * r ≤ d := by omega
  have h2r_lt_N : 2 * r < N := by omega
  have hmin : min (N * (N - 1) / 2) (N * (k - 1) / 2) = N * d / 2 := by
    rcases le_total N k with h | h
    · have : d = N - 1 := min_eq_left (by omega)
      rw [this, min_eq_left (Nat.div_le_div_right (Nat.mul_le_mul_left N (by omega)))]
    · have : d = k - 1 := min_eq_right (by omega)
      rw [this, min_eq_right (Nat.div_le_div_right (Nat.mul_le_mul_left N (by omega)))]
  rw [hmin]
  let circMap : Fin N × ℕ → Fin N × Fin N :=
    fun p => orient p.1 ⟨(p.1.val + p.2) % N, Nat.mod_lt _ hNpos⟩
  let dom : Finset (Fin N × ℕ) := Finset.univ ×ˢ Finset.Icc 1 r
  let E_circ : Finset (Fin N × Fin N) := dom.image circMap
  have hcirc_lt : ∀ e ∈ E_circ, e.1.val < e.2.val := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨i, s⟩, hmem, rfl⟩
    have hs : 1 ≤ s ∧ s ≤ r := Finset.mem_Icc.mp (Finset.mem_product.mp hmem).2
    apply orient_lt
    intro heq
    have hv : i.val = (i.val + s) % N := congrArg Fin.val heq
    rw [add_mod_val i.isLt (by omega)] at hv
    split_ifs at hv <;> omega
  have hcirc_inj : Set.InjOn circMap dom := by
    intro ⟨i, s⟩ hi ⟨j, t⟩ hj heq
    have hs : 1 ≤ s ∧ s ≤ r := Finset.mem_Icc.mp (Finset.mem_product.mp hi).2
    have ht : 1 ≤ t ∧ t ≤ r := Finset.mem_Icc.mp (Finset.mem_product.mp hj).2
    rw [orient_eq_iff] at heq
    rcases heq with ⟨hij, h2⟩ | ⟨h1, h2⟩
    · have hijv : i.val = j.val := congrArg Fin.val hij
      have h2v : (i.val + s) % N = (j.val + t) % N := congrArg Fin.val h2
      rw [add_mod_val i.isLt (by omega), add_mod_val j.isLt (by omega)] at h2v
      have hst : s = t := by split_ifs at h2v <;> omega
      exact Prod.ext hij hst
    · exfalso
      have h1v : i.val = (j.val + t) % N := congrArg Fin.val h1
      have h2v : (i.val + s) % N = j.val := congrArg Fin.val h2
      rw [add_mod_val j.isLt (by omega)] at h1v
      rw [add_mod_val i.isLt (by omega)] at h2v
      split_ifs at h1v h2v <;> omega
  have hcirc_card : E_circ.card = N * r := by
    rw [Finset.card_image_of_injOn hcirc_inj, Finset.card_product, Finset.card_fin, Nat.card_Icc]
    simp
  have hcirc_deg : ∀ v : Fin N, degree E_circ v ≤ 2 * r := by
    intro v
    rw [degree_eq_card_or hcirc_lt v]
    let S₁ : Finset (Fin N × Fin N) :=
      (Finset.Icc 1 r).image (fun s => orient v ⟨(v.val + s) % N, Nat.mod_lt _ hNpos⟩)
    let S₂ : Finset (Fin N × Fin N) :=
      (Finset.Icc 1 r).image (fun s => orient ⟨(v.val + (N - s)) % N, Nat.mod_lt _ hNpos⟩ v)
    have hsub : E_circ.filter (fun e => e.1 = v ∨ e.2 = v) ⊆ S₁ ∪ S₂ := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heC, hv⟩
      rcases Finset.mem_image.mp heC with ⟨⟨i, s⟩, hmem, rfl⟩
      have hs : 1 ≤ s ∧ s ≤ r := Finset.mem_Icc.mp (Finset.mem_product.mp hmem).2
      have hpair : i = v ∨ (⟨(i.val + s) % N, Nat.mod_lt _ hNpos⟩ : Fin N) = v := by
        unfold circMap orient at hv
        split_ifs at hv <;> simpa [or_comm] using hv
      rw [Finset.mem_union]
      rcases hpair with rfl | h2
      · exact Or.inl (Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr hs, rfl⟩)
      · right
        have hi_eq : (⟨(v.val + (N - s)) % N, Nat.mod_lt _ hNpos⟩ : Fin N) = i := by
          apply Fin.ext
          dsimp only
          have h2v : (i.val + s) % N = v.val := congrArg Fin.val h2
          rw [add_mod_val i.isLt (by omega)] at h2v
          rw [add_mod_val v.isLt (by omega)]
          split_ifs at h2v ⊢ <;> omega
        refine Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr hs, ?_⟩
        simp only [circMap, hi_eq, h2]
    calc (E_circ.filter (fun e => e.1 = v ∨ e.2 = v)).card
        ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 r).card + (Finset.Icc 1 r).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * r := by simp [Nat.card_Icc]; omega
  by_cases hpar : d % 2 = 0
  · refine ⟨E_circ, isAcyclic_of_lt hcirc_lt, fun v => ?_, ?_⟩
    · have := hcirc_deg v; omega
    · have hd_eq : d = 2 * r := by omega
      rw [hcirc_card, hd_eq]
      have : N * (2 * r) = 2 * (N * r) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
  · have hd_eq : d = 2 * r + 1 := by omega
    have h2r1_lt_N : 2 * r + 1 < N := by omega
    let m := N / 2
    let matchMap : ℕ → Fin N × Fin N := fun j =>
      if hj : j < m then (⟨j, by omega⟩, ⟨j + m, by omega⟩)
      else (⟨0, hNpos⟩, ⟨0, hNpos⟩)
    let E_match : Finset (Fin N × Fin N) := (Finset.range m).image matchMap
    have hmatch_lt : ∀ e ∈ E_match, e.1.val < e.2.val := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
      have hjm : j < m := Finset.mem_range.mp hj
      simp only [matchMap, dif_pos hjm]; omega
    have hmatch_inj : Set.InjOn matchMap (Finset.range m) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < m := Finset.mem_range.mp hj₁
      have h2 : j₂ < m := Finset.mem_range.mp hj₂
      simp only [matchMap, dif_pos h1, dif_pos h2, Prod.mk.injEq, Fin.ext_iff] at heq
      exact heq.1
    have hmatch_card : E_match.card = m := by
      rw [Finset.card_image_of_injOn hmatch_inj, Finset.card_range]
    have hdisj : Disjoint E_circ E_match := by
      rw [Finset.disjoint_left]
      intro e heC heM
      rcases Finset.mem_image.mp heC with ⟨⟨i, s⟩, hi, rfl⟩
      rcases Finset.mem_image.mp heM with ⟨j, hj, heq⟩
      have hs : 1 ≤ s ∧ s ≤ r := Finset.mem_Icc.mp (Finset.mem_product.mp hi).2
      have hjm : j < m := Finset.mem_range.mp hj
      simp only [matchMap, dif_pos hjm, circMap, orient] at heq
      split_ifs at heq with hlt <;> simp only [Prod.mk.injEq, Fin.ext_iff] at heq
      · have hv := heq.2
        rw [add_mod_val i.isLt (by omega)] at hv
        split_ifs at hv <;> omega
      · have hv := heq.1
        rw [add_mod_val i.isLt (by omega)] at hv
        split_ifs at hv <;> omega
    have hmatch_deg : ∀ v : Fin N, degree E_match v ≤ 1 := by
      intro v
      rw [degree_eq_card_or hmatch_lt v]
      let target : Fin N × Fin N :=
        if hv : v.val < m then (v, ⟨v.val + m, by omega⟩)
        else (⟨v.val - m, by omega⟩, v)
      have hsub : E_match.filter (fun e => e.1 = v ∨ e.2 = v) ⊆ {target} := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heM, hve⟩
        rcases Finset.mem_image.mp heM with ⟨j, hj, rfl⟩
        have hjm : j < m := Finset.mem_range.mp hj
        simp only [matchMap, dif_pos hjm, Finset.mem_singleton, target] at hve ⊢
        split_ifs with hv <;> simp only [Prod.mk.injEq, Fin.ext_iff] at hve ⊢ <;> omega
      exact (Finset.card_le_card hsub).trans (by simp)
    have hunion_lt : ∀ e ∈ E_circ ∪ E_match, e.1.val < e.2.val := by
      intro e he
      rcases Finset.mem_union.mp he with h | h
      · exact hcirc_lt e h
      · exact hmatch_lt e h
    refine ⟨E_circ ∪ E_match, isAcyclic_of_lt hunion_lt, fun v => ?_, ?_⟩
    · have hdu := degree_union_le E_circ E_match v
      have hc := hcirc_deg v
      have hm := hmatch_deg v
      omega
    · rw [Finset.card_union_of_disjoint hdisj, hcirc_card, hmatch_card, hd_eq]
      have : N * (2 * r + 1) = 2 * (N * r) + N := by ring
      rw [this]; omega

end OMA.P_mo_77804_c2

theorem OMA.solution : type_of% @OMA.S_mo_77804_c2.main := by
  intro N k hk
  refine ⟨OMA.P_mo_77804_c2.exists_witness N k hk, ?_⟩
  rintro m ⟨E, hacyc, hdeg, rfl⟩
  refine le_min (OMA.P_mo_77804_c2.card_le_choose_two hacyc) ?_
  have hsum : 2 * E.card ≤ N * (k - 1) := by
    calc 2 * E.card
        = ∑ v : Fin N, OMA.S_mo_77804_c2.degree E v := (OMA.P_mo_77804_c2.sum_degree E).symm
      _ ≤ ∑ _v : Fin N, (k - 1) := Finset.sum_le_sum (fun v _ => by have := hdeg v; omega)
      _ = N * (k - 1) := by simp
  omega
