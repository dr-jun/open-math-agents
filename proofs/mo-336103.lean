import OMAStatements.S_mo_336103

open Pointwise

namespace OMA.P_mo_336103

private lemma upper :
    ∀ X : Finset (Equiv.Perm (Fin 3)), 3 < X.card →
      Subgroup.closure (X : Set (Equiv.Perm (Fin 3))) = ⊤ → X * X * X = Finset.univ := by
  intro X hX _
  have hcardG : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  have hXX : ∀ g : Equiv.Perm (Fin 3), ∃ a ∈ X, ∃ b ∈ X, a * b = g := by
    intro g
    let Y : Finset (Equiv.Perm (Fin 3)) := X.image (fun x => g * x⁻¹)
    have hY : Y.card = X.card :=
      Finset.card_image_of_injective X (fun a b h => inv_injective (mul_left_cancel h))
    have hU : (X ∪ Y).card ≤ 6 := (Finset.card_le_univ _).trans_eq hcardG
    have hI : 0 < (X ∩ Y).card := by
      have h := Finset.card_union_add_card_inter X Y
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hI
    have haX : a ∈ X := (Finset.mem_inter.mp ha).1
    obtain ⟨b, hbX, hb⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ha).2
    refine ⟨a, haX, b, hbX, ?_⟩
    rw [← hb, mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  ext g
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨a, ha, b, hb, hab⟩ := hXX (g * x0⁻¹)
  have heq : a * b * x0 = g := by rw [hab, mul_assoc, inv_mul_cancel, mul_one]
  rw [← heq]
  exact Finset.mul_mem_mul (Finset.mul_mem_mul ha hb) hx0

private def s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
private def s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private lemma gen_s3 (σ : Equiv.Perm (Fin 3)) :
    σ ∈ Subgroup.closure (({s01, s02, s12} : Set (Equiv.Perm (Fin 3)))) := by
  have hs01 : s01 ∈ Subgroup.closure ({s01, s02, s12} : Set (Equiv.Perm (Fin 3))) :=
    Subgroup.subset_closure (Or.inl rfl)
  have hs02 : s02 ∈ Subgroup.closure ({s01, s02, s12} : Set (Equiv.Perm (Fin 3))) :=
    Subgroup.subset_closure (Or.inr (Or.inl rfl))
  have hs12 : s12 ∈ Subgroup.closure ({s01, s02, s12} : Set (Equiv.Perm (Fin 3))) :=
    Subgroup.subset_closure (Or.inr (Or.inr rfl))
  have a01_0 : s01 0 = 1 := Equiv.swap_apply_left 0 1
  have a01_1 : s01 1 = 0 := Equiv.swap_apply_right 0 1
  have a01_2 : s01 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have a02_0 : s02 0 = 2 := Equiv.swap_apply_left 0 2
  have a02_1 : s02 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have a02_2 : s02 2 = 0 := Equiv.swap_apply_right 0 2
  have a12_0 : s12 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have a12_1 : s12 1 = 2 := Equiv.swap_apply_left 1 2
  have a12_2 : s12 2 = 1 := Equiv.swap_apply_right 1 2
  have mk_eq : ∀ τ : Equiv.Perm (Fin 3), σ 0 = τ 0 → σ 1 = τ 1 → σ 2 = τ 2 → σ = τ := by
    intro τ h0 h1 h2; apply Equiv.ext; intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have f3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro x; fin_cases x <;> decide
  have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have h02 : σ 0 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  rcases f3 (σ 0) with h0 | h0 | h0 <;>
  rcases f3 (σ 1) with h1 | h1 | h1 <;>
  rcases f3 (σ 2) with h2 | h2 | h2
  all_goals try exact absurd (h0.trans h1.symm) h01
  all_goals try exact absurd (h0.trans h2.symm) h02
  all_goals try exact absurd (h1.trans h2.symm) h12
  · rw [mk_eq 1 h0 h1 h2]; exact Subgroup.one_mem _
  · rw [mk_eq s12 (h0.trans a12_0.symm) (h1.trans a12_1.symm) (h2.trans a12_2.symm)]; exact hs12
  · rw [mk_eq s01 (h0.trans a01_0.symm) (h1.trans a01_1.symm) (h2.trans a01_2.symm)]; exact hs01
  · rw [mk_eq (s01 * s12)
      (by rw [Equiv.Perm.mul_apply, a12_0, a01_0]; exact h0)
      (by rw [Equiv.Perm.mul_apply, a12_1, a01_2]; exact h1)
      (by rw [Equiv.Perm.mul_apply, a12_2, a01_1]; exact h2)]
    exact Subgroup.mul_mem _ hs01 hs12
  · rw [mk_eq (s12 * s01)
      (by rw [Equiv.Perm.mul_apply, a01_0, a12_1]; exact h0)
      (by rw [Equiv.Perm.mul_apply, a01_1, a12_0]; exact h1)
      (by rw [Equiv.Perm.mul_apply, a01_2, a12_2]; exact h2)]
    exact Subgroup.mul_mem _ hs12 hs01
  · rw [mk_eq s02 (h0.trans a02_0.symm) (h1.trans a02_1.symm) (h2.trans a02_2.symm)]; exact hs02

private lemma proof :
    IsLeast {t : ℕ | ∀ X : Finset (Equiv.Perm (Fin 3)), t < X.card →
      Subgroup.closure (X : Set (Equiv.Perm (Fin 3))) = ⊤ → X * X * X = Finset.univ} 3 := by
  refine ⟨upper, ?_⟩
  intro t ht
  by_contra hlt
  push_neg at hlt
  let X : Finset (Equiv.Perm (Fin 3)) := {s01, s02, s12}
  have h01_02 : s01 ≠ s02 := fun h => by
    have := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
    have e1 : s01 0 = 1 := Equiv.swap_apply_left 0 1
    have e2 : s02 0 = 2 := Equiv.swap_apply_left 0 2
    rw [e1, e2] at this; exact absurd this (by decide)
  have h01_12 : s01 ≠ s12 := fun h => by
    have := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
    have e1 : s01 0 = 1 := Equiv.swap_apply_left 0 1
    have e2 : s12 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    rw [e1, e2] at this; exact absurd this (by decide)
  have h02_12 : s02 ≠ s12 := fun h => by
    have := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
    have e1 : s02 0 = 2 := Equiv.swap_apply_left 0 2
    have e2 : s12 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    rw [e1, e2] at this; exact absurd this (by decide)
  have hcardX : X.card = 3 := by
    have hn1 : s01 ∉ ({s02, s12} : Finset (Equiv.Perm (Fin 3))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with e | hm2
      · exact h01_02 e
      · exact h01_12 (Finset.mem_singleton.mp hm2)
    have hn2 : s02 ∉ ({s12} : Finset (Equiv.Perm (Fin 3))) := by
      intro hm; exact h02_12 (Finset.mem_singleton.mp hm)
    change (insert s01 (insert s02 ({s12} : Finset (Equiv.Perm (Fin 3))))).card = 3
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2, Finset.card_singleton]
  have hset : (X : Set (Equiv.Perm (Fin 3))) = {s01, s02, s12} := by
    ext σ; simp only [X, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hgen : Subgroup.closure (X : Set (Equiv.Perm (Fin 3))) = ⊤ := by
    rw [hset]; exact top_unique fun σ _ => gen_s3 σ
  have hfull : X * X * X = Finset.univ := ht X (by omega) hgen
  have h1mem : (1 : Equiv.Perm (Fin 3)) ∈ X * X * X := by
    rw [hfull]; exact Finset.mem_univ _
  obtain ⟨ab, hab, c, hc, habc⟩ := Finset.mem_mul.mp h1mem
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hab
  have hsign : ∀ x ∈ X, Equiv.Perm.sign x = -1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Equiv.Perm.sign_swap (by decide)
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact Equiv.Perm.sign_swap (by decide)
      · rw [Finset.mem_singleton.mp hx2]; exact Equiv.Perm.sign_swap (by decide)
  have hodd : Equiv.Perm.sign (a * b * c) = -1 := by
    rw [map_mul, map_mul, hsign a ha, hsign b hb, hsign c hc]
    decide
  rw [habc, map_one] at hodd
  exact absurd hodd (by decide)

end OMA.P_mo_336103

theorem OMA.solution : type_of% @OMA.S_mo_336103.main :=
  OMA.P_mo_336103.proof
