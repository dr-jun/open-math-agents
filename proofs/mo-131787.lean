import OMAStatements.S_mo_131787

namespace OMA.P_mo_131787

open OMA.S_mo_131787

private lemma meet_triple {α : Type} [SemilatticeInf α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (a b c : α) :
    (a ⊓ b) ⊓ c = a ⊓ b ∨ (a ⊓ b) ⊓ c = a ⊓ c ∨ (a ⊓ b) ⊓ c = b ⊓ c := by
  have h1 : a ⊓ b ∈ Set.Iic a := inf_le_left
  have h2 : a ⊓ c ∈ Set.Iic a := inf_le_left
  rcases (hchain a).total h1 h2 with hab_ac | hac_ab
  · left
    exact inf_eq_left.mpr (hab_ac.trans inf_le_right)
  · right; left
    have hle : a ⊓ c ≤ b := hac_ab.trans inf_le_right
    exact le_antisymm (inf_le_inf_right c inf_le_left)
      (le_inf (le_inf inf_le_left hle) inf_le_right)

private lemma lcaStep_idem {α : Type} [Fintype α] [DecidableEq α] [SemilatticeInf α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (S : Finset α) :
    lcaStep (lcaStep S) = lcaStep S := by
  apply Finset.Subset.antisymm _ Finset.subset_union_left
  intro z hz
  have hmem_lca : ∀ w ∈ lcaStep S, ∃ a ∈ S, ∃ b ∈ S, w = a ⊓ b := by
    intro w hw
    simp only [lcaStep, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hw
    rcases hw with hS | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    · exact ⟨w, hS, w, hS, (inf_idem w).symm⟩
    · exact ⟨a, ha, b, hb, rfl⟩
  have hpair : ∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ lcaStep S := fun a ha b hb =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
  rw [lcaStep] at hz
  rcases Finset.mem_union.mp hz with h1 | h2
  · exact h1
  · obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    obtain ⟨a, ha, b, hb, rfl⟩ := hmem_lca u hu
    obtain ⟨c, hc, d, hd, rfl⟩ := hmem_lca v hv
    have step1 : ∃ x ∈ S, ∃ y ∈ S, (a ⊓ b) ⊓ c = x ⊓ y := by
      rcases meet_triple hchain a b c with h | h | h
      · exact ⟨a, ha, b, hb, h⟩
      · exact ⟨a, ha, c, hc, h⟩
      · exact ⟨b, hb, c, hc, h⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := step1
    rw [← inf_assoc, hxy]
    rcases meet_triple hchain x y d with h | h | h
    · rw [h]; exact hpair x hx y hy
    · rw [h]; exact hpair x hx d hd
    · rw [h]; exact hpair y hy d hd

private lemma lcaStep_iter {α : Type} [Fintype α] [DecidableEq α] [SemilatticeInf α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (S : Finset α) (m : ℕ) :
    (lcaStep^[m] S) ⊆ lcaStep S := by
  induction m with
  | zero => exact Finset.subset_union_left
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hmono : lcaStep (lcaStep^[k] S) ⊆ lcaStep (lcaStep S) := by
      intro x hx
      rw [lcaStep] at hx ⊢
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product] at hx ⊢
      rcases hx with h | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      · exact Or.inl (ih h)
      · exact Or.inr ⟨(a, b), ⟨ih ha, ih hb⟩, rfl⟩
    exact hmono.trans (lcaStep_idem hchain S).subset

private lemma lcaStep_card_le {α : Type} [Fintype α] [DecidableEq α] [SemilatticeInf α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) :
    ∀ n (S : Finset α), S.card = n → S.Nonempty → (lcaStep S).card ≤ 2 * n - 1 := by
  intro n
  induction n with
  | zero => intro S hc hne; exfalso; exact absurd hc (Nat.ne_of_gt hne.card_pos)
  | succ k ih =>
    intro S hc hne
    cases k with
    | zero =>
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
      have : lcaStep {a} = {a} := by ext x; simp [lcaStep]
      rw [this]; simp
    | succ r =>
      obtain ⟨m, hmS⟩ := hne
      let S' := S.erase m
      have hSc : S.card = r + 2 := hc
      have hc' : S'.card = r + 1 := by
        show (S.erase m).card = r + 1
        rw [Finset.card_erase_of_mem hmS, hSc]; omega
      have hne' : S'.Nonempty := Finset.card_pos.mp (by rw [hc']; omega)
      have hih : (lcaStep S').card ≤ 2 * (r + 1) - 1 := ih S' hc' hne'
      let M := S'.image (fun x => m ⊓ x)
      have hsub : lcaStep S ⊆ lcaStep S' ∪ insert m M := by
        intro z hz
        rw [lcaStep] at hz
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product] at hz
        rcases hz with hS | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        · by_cases hzm : z = m
          · exact Finset.mem_union_right _ (by simp [hzm])
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzm, hS⟩))
        · by_cases ham : a = m
          · rw [ham]
            by_cases hbm : b = m
            · rw [hbm]; exact Finset.mem_union_right _ (by simp)
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hbm, hb⟩)))
          · by_cases hbm : b = m
            · subst hbm
              rw [inf_comm]
              exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨ham, ha⟩)))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ham, ha⟩, Finset.mem_erase.mpr ⟨hbm, hb⟩⟩, rfl⟩))
      have hMne : M.Nonempty := hne'.image _
      have hex_max : ∀ T : Finset α, T.Nonempty → (∀ u ∈ T, u ∈ Set.Iic m) →
          ∃ w ∈ T, ∀ u ∈ T, u ≤ w := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro h; exact absurd h Finset.not_nonempty_empty
        | insert a T haT ihT =>
          intro _ hsubT
          by_cases hT : T.Nonempty
          · have hTsub : ∀ u ∈ T, u ∈ Set.Iic m := fun u hu => hsubT u (Finset.mem_insert_of_mem hu)
            obtain ⟨b, hbT, hbmax⟩ := ihT hT hTsub
            rcases (hchain m).total (hsubT a (Finset.mem_insert_self a T)) (hTsub b hbT) with hab | hba
            · exact ⟨b, Finset.mem_insert_of_mem hbT, fun u hu => by
                rcases Finset.mem_insert.mp hu with rfl | huT
                · exact hab
                · exact hbmax u huT⟩
            · exact ⟨a, Finset.mem_insert_self a T, fun u hu => by
                rcases Finset.mem_insert.mp hu with rfl | huT
                · exact le_rfl
                · exact (hbmax u huT).trans hba⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hT
            subst hT
            exact ⟨a, Finset.mem_singleton_self a, fun u hu => by rw [Finset.mem_singleton.mp hu]⟩
      have hMsub : ∀ u ∈ M, u ∈ Set.Iic m := fun u hu => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu; exact inf_le_left
      obtain ⟨w, hwM, hwmax⟩ := hex_max M hMne hMsub
      have hsub2 : lcaStep S ⊆ lcaStep S' ∪ {m, w} := by
        intro z hz
        have h1 := hsub hz
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
        rcases h1 with hL | rfl | hzM
        · exact Or.inl hL
        · exact Or.inr (Or.inl rfl)
        · by_cases hzw : z = w
          · exact Or.inr (Or.inr hzw)
          · left
            obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hzM
            obtain ⟨x2, hx2, hw_eq⟩ := Finset.mem_image.mp hwM
            have hcmp : m ⊓ x1 ≤ m ⊓ x2 := by rw [hw_eq]; exact hwmax (m ⊓ x1) hzM
            have hlt : m ⊓ x1 < m ⊓ x2 := lt_of_le_of_ne hcmp (by rwa [hw_eq])
            have heq : m ⊓ x1 = x1 ⊓ x2 := by
              apply le_antisymm
              · exact le_inf inf_le_right (hcmp.trans inf_le_right)
              · rcases (hchain x2).total (inf_le_right : x1 ⊓ x2 ≤ x2) (inf_le_right : m ⊓ x2 ≤ x2) with hle | hge
                · exact le_inf (hle.trans inf_le_left) inf_le_left
                · have : m ⊓ x2 ≤ m ⊓ x1 := le_inf inf_le_left (hge.trans inf_le_left)
                  exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)
            rw [heq]
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(x1, x2), Finset.mem_product.mpr ⟨hx1, hx2⟩, rfl⟩)
      have hcard_le : (lcaStep S).card ≤ (lcaStep S').card + ({m, w} : Finset α).card :=
        (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
      have hpair_le : ({m, w} : Finset α).card ≤ 2 := Finset.card_le_two
      omega

private lemma proof : ∀ (α : Type) [Fintype α] [DecidableEq α] [SemilatticeInf α],
    (∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) →
    ∀ S : Finset α, S.Nonempty → ∀ m : ℕ, (lcaStep^[m] S).card ≤ 2 * S.card - 1 := by
  intro α _ _ _ hchain S hne m
  exact (Finset.card_le_card (lcaStep_iter hchain S m)).trans
    (lcaStep_card_le hchain S.card S rfl hne)

end OMA.P_mo_131787

theorem OMA.solution : type_of% @OMA.S_mo_131787.main :=
  OMA.P_mo_131787.proof
