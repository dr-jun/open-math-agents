import OMAStatements.S_mo_110728

theorem OMA.solution : type_of% @OMA.S_mo_110728.main := by
  constructor
  · intro R hR hric a b c d
    rcases hR with ⟨h1, h2, h3, _⟩
    have hr : ∀ y z : Fin 3, R 0 y 0 z + R 1 y 1 z + R 2 y 2 z = 0 := by
      intro y z
      simpa [OMA.S_mo_110728.Ric, Fin.sum_univ_three] using hric y z
    have ezL : ∀ u v w : Fin 3, R u u v w = 0 := fun u v w => by linarith [h1 u u v w]
    have ezR : ∀ u v w : Fin 3, R u v w w = 0 := fun u v w => by linarith [h2 u v w w]
    have e00 := hr 0 0; have e11 := hr 1 1; have e22 := hr 2 2
    have e01 := hr 0 1; have e02 := hr 0 2; have e12 := hr 1 2
    have z0000 := ezL 0 0 0; have z1111 := ezL 1 1 1; have z2222 := ezL 2 2 2
    have z0001 := ezL 0 0 1; have z0002 := ezL 0 0 2; have z1112 := ezL 1 1 2
    have z1011 := ezR 1 0 1; have z2022 := ezR 2 0 2; have z2122 := ezR 2 1 2
    have s1010 : R 1 0 1 0 = R 0 1 0 1 := by linarith [h1 0 1 1 0, h2 0 1 0 1]
    have s2020 : R 2 0 2 0 = R 0 2 0 2 := by linarith [h1 0 2 2 0, h2 0 2 0 2]
    have s2121 : R 2 1 2 1 = R 1 2 1 2 := by linarith [h1 1 2 2 1, h2 1 2 1 2]
    have k01 : R 0 1 0 1 = 0 := by linarith
    have k02 : R 0 2 0 2 = 0 := by linarith
    have k12 : R 1 2 1 2 = 0 := by linarith
    have k2021 : R 2 0 2 1 = 0 := by linarith
    have k1012 : R 1 0 1 2 = 0 := by linarith
    have k0102 : R 0 1 0 2 = 0 := by linarith
    have hbasis : ∀ x y z w : Fin 3,
        (x = 0 ∧ y = 1 ∧ z = 0 ∧ w = 1) ∨ (x = 0 ∧ y = 2 ∧ z = 0 ∧ w = 2) ∨
        (x = 1 ∧ y = 2 ∧ z = 1 ∧ w = 2) ∨ (x = 2 ∧ y = 0 ∧ z = 2 ∧ w = 1) ∨
        (x = 1 ∧ y = 0 ∧ z = 1 ∧ w = 2) ∨ (x = 0 ∧ y = 1 ∧ z = 0 ∧ w = 2) →
        R x y z w = 0 := by
      rintro x y z w (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
      · exact k01
      · exact k02
      · exact k12
      · exact k2021
      · exact k1012
      · exact k0102
    have hnorm : ∀ x y z w : Fin 3, x.val < y.val → z.val < w.val → R x y z w = 0 := by
      intro x y z w hxy hzw
      have hp : ∀ u v : Fin 3, u.val < v.val → (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := by
        intro u v huv; fin_cases u <;> fin_cases v <;> simp at huv ⊢
      have k0102' : R 0 2 0 1 = 0 := by rw [h3]; exact k0102
      have k0112 : R 0 1 1 2 = 0 := by rw [h1 0 1 1 2, k1012, neg_zero]
      have k1201 : R 1 2 0 1 = 0 := by rw [h3]; exact k0112
      have k0212 : R 0 2 1 2 = 0 := by rw [h1 0 2 1 2, h2 2 0 1 2, k2021, neg_zero, neg_zero]
      have k1202 : R 1 2 0 2 = 0 := by rw [h3]; exact k0212
      rcases hp x y hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hp z w hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact k01
      · exact k0102
      · exact k0112
      · exact k0102'
      · exact k02
      · exact k0212
      · exact k1201
      · exact k1202
      · exact k12
    by_cases hab : a = b
    · subst hab; exact ezL a c d
    · by_cases hcd : c = d
      · subst hcd; exact ezR a b c
      · rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun h => hab (Fin.ext h)) with h1lt | h1gt <;>
        rcases lt_or_gt_of_ne (show c.val ≠ d.val from fun h => hcd (Fin.ext h)) with h2lt | h2gt
        · exact hnorm a b c d h1lt h2lt
        · rw [h2 a b c d, hnorm a b d c h1lt h2gt, neg_zero]
        · rw [h1 a b c d, hnorm b a c d h1gt h2lt, neg_zero]
        · rw [h1 a b c d, h2 b a c d, hnorm b a d c h1gt h2gt, neg_zero, neg_zero]
  · intro n hn
    let f : Fin n → Fin n → ℝ := fun a b =>
      if (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨
         (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) then 1
      else if (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨
              (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) then -1
      else 0
    have hfsym : ∀ a b, f a b = f b a := by
      intro a b
      have hs1 : ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨
          (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2)) ↔
          ((b.val = 0 ∧ a.val = 1) ∨ (b.val = 1 ∧ a.val = 0) ∨
          (b.val = 2 ∧ a.val = 3) ∨ (b.val = 3 ∧ a.val = 2)) :=
        ⟨fun h => h.elim (fun ⟨x, y⟩ => Or.inr (Or.inl ⟨y, x⟩)) fun h =>
          h.elim (fun ⟨x, y⟩ => Or.inl ⟨y, x⟩) fun h =>
          h.elim (fun ⟨x, y⟩ => Or.inr (Or.inr (Or.inr ⟨y, x⟩)))
                 (fun ⟨x, y⟩ => Or.inr (Or.inr (Or.inl ⟨y, x⟩))),
         fun h => h.elim (fun ⟨x, y⟩ => Or.inr (Or.inl ⟨y, x⟩)) fun h =>
          h.elim (fun ⟨x, y⟩ => Or.inl ⟨y, x⟩) fun h =>
          h.elim (fun ⟨x, y⟩ => Or.inr (Or.inr (Or.inr ⟨y, x⟩)))
                 (fun ⟨x, y⟩ => Or.inr (Or.inr (Or.inl ⟨y, x⟩)))⟩
      have hs2 : ((a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨
          (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1)) ↔
          ((b.val = 0 ∧ a.val = 2) ∨ (b.val = 2 ∧ a.val = 0) ∨
          (b.val = 1 ∧ a.val = 3) ∨ (b.val = 3 ∧ a.val = 1)) :=
        ⟨fun h => h.elim (fun ⟨x, y⟩ => Or.inr (Or.inl ⟨y, x⟩)) fun h =>
          h.elim (fun ⟨x, y⟩ => Or.inl ⟨y, x⟩) fun h =>
          h.elim (fun ⟨x, y⟩ => Or.inr (Or.inr (Or.inr ⟨y, x⟩)))
                 (fun ⟨x, y⟩ => Or.inr (Or.inr (Or.inl ⟨y, x⟩))),
         fun h => h.elim (fun ⟨x, y⟩ => Or.inr (Or.inl ⟨y, x⟩)) fun h =>
          h.elim (fun ⟨x, y⟩ => Or.inl ⟨y, x⟩) fun h =>
          h.elim (fun ⟨x, y⟩ => Or.inr (Or.inr (Or.inr ⟨y, x⟩)))
                 (fun ⟨x, y⟩ => Or.inr (Or.inr (Or.inl ⟨y, x⟩)))⟩
      dsimp only [f]
      simp only [hs1, hs2]
    have hfdiag : ∀ a, f a a = 0 := by
      intro a; dsimp only [f]
      split_ifs <;> first | omega | rfl
    let R : Fin n → Fin n → Fin n → Fin n → ℝ := fun a b c d =>
      f a b * ((if a = c ∧ b = d then 1 else 0) - (if a = d ∧ b = c then 1 else 0))
    refine ⟨R, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a b c d
      dsimp only [R]
      rw [hfsym b a]
      simp only [and_comm]
      ring
    · intro a b c d
      dsimp only [R]
      ring
    · intro a b c d
      dsimp only [R]
      by_cases h1 : a = c ∧ b = d
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · by_cases h2 : a = d ∧ b = c
        · rcases h2 with ⟨rfl, rfl⟩
          have h1' : ¬ (b = a ∧ a = b) := fun ⟨x, y⟩ => h1 ⟨y, x⟩
          rw [hfsym a b]; simp [h1, h1']
        · have h3 : ¬ (c = a ∧ d = b) := fun ⟨hc, hd⟩ => h1 ⟨hc.symm, hd.symm⟩
          have h4 : ¬ (c = b ∧ d = a) := fun ⟨hc, hd⟩ => h2 ⟨hd.symm, hc.symm⟩
          simp [h1, h2, h3, h4]
    · intro a b c d
      have hterm : ∀ x y z w : Fin n, x ≠ z → x ≠ w → R x y z w = 0 := by
        intro x y z w hxz hxw
        dsimp only [R]
        simp [hxz, hxw]
      by_cases hab : a = b
      · subst hab
        have hbc1 : R a a c d = 0 := by dsimp only [R]; simp [hfdiag]
        rw [hbc1, zero_add]
        dsimp only [R]
        rw [hfsym c a]
        by_cases hac : a = c <;> by_cases had : a = d <;> by_cases hcd : c = d <;>
          simp [hac, had, hcd, eq_comm]
      · by_cases hbc : b = c
        · subst hbc
          have h0 : R b b a d = 0 := by dsimp only [R]; simp [hfdiag]
          rw [h0, add_zero]
          dsimp only [R]
          rw [hfsym b a]
          by_cases had : a = d <;> by_cases hbd : b = d <;>
            simp [hab, had, hbd, eq_comm]
        · by_cases hca : c = a
          · subst hca
            have h0 : R c c b d = 0 := by dsimp only [R]; simp [hfdiag]
            rw [h0, add_zero]
            dsimp only [R]
            rw [hfsym b c]
            by_cases hbd : b = d <;> by_cases hcd : c = d <;>
              simp [hbc, hbd, hcd, eq_comm]
          · have h1 : R a b c d = 0 := by
              dsimp only [R]
              have : ¬ (a = c ∧ b = d) := fun h => hca h.1.symm
              have : ¬ (a = d ∧ b = c) := fun h => hbc h.2
              simp [*]
            have h2 : R b c a d = 0 := by
              dsimp only [R]
              have : ¬ (b = a ∧ c = d) := fun h => hab h.1.symm
              have : ¬ (b = d ∧ c = a) := fun h => hca h.2
              simp [*]
            have h3 : R c a b d = 0 := by
              dsimp only [R]
              have : ¬ (c = b ∧ a = d) := fun h => hbc h.1.symm
              have : ¬ (c = d ∧ a = b) := fun h => hab h.2
              simp [*]
            rw [h1, h2, h3, add_zero, add_zero]
    · intro b d
      dsimp only [OMA.S_mo_110728.Ric, R]
      have hterm : ∀ a : Fin n,
          f a b * ((if a = a ∧ b = d then (1 : ℝ) else 0) - (if a = d ∧ b = a then 1 else 0)) =
          if b = d then f a b else 0 := by
        intro a
        by_cases hbd : b = d
        · subst hbd
          by_cases hab : a = b
          · subst hab; simp [hfdiag]
          · simp [hab, Ne.symm hab]
        · by_cases had : a = d
          · subst had
            simp [hbd]
          · simp [hbd, had]
      have hsum : (∑ a : Fin n,
          f a b * ((if a = a ∧ b = d then (1 : ℝ) else 0) - (if a = d ∧ b = a then 1 else 0))) =
          ∑ a : Fin n, if b = d then f a b else 0 := Finset.sum_congr rfl fun a _ => hterm a
      rw [hsum]
      by_cases hbd : b = d
      · subst hbd
        simp only [if_true]
        let i0 : Fin n := ⟨0, by omega⟩
        let i1 : Fin n := ⟨1, by omega⟩
        let i2 : Fin n := ⟨2, by omega⟩
        let i3 : Fin n := ⟨3, by omega⟩
        have hsub : ({i0, i1, i2, i3} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · have hne01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
          have hne02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
          have hne03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
          have hne12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
          have hne13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
          have hne23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
            hne01, hne02, hne03, hne12, hne13, hne23, or_self, not_false_eq_true]
          dsimp only [f, i0, i1, i2, i3]
          by_cases h0 : b.val = 0
          · simp [h0]
          · by_cases h1 : b.val = 1
            · simp [h1]
            · by_cases h2 : b.val = 2
              · simp [h2]
              · by_cases h3 : b.val = 3
                · simp [h3]
                · simp [h0, h1, h2, h3]
        · intro a _ ha
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
          have h0 : a.val ≠ 0 := fun h => ha.1 (Fin.ext h)
          have h1 : a.val ≠ 1 := fun h => ha.2.1 (Fin.ext h)
          have h2 : a.val ≠ 2 := fun h => ha.2.2.1 (Fin.ext h)
          have h3 : a.val ≠ 3 := fun h => ha.2.2.2 (Fin.ext h)
          dsimp only [f]; simp [h0, h1, h2, h3]
      · simp [hbd]
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
      dsimp only [R, f]
      simp [Fin.ext_iff]
