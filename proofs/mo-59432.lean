import OMAStatements.S_mo_59432

namespace OMA.P_mo_59432

open Pointwise

private lemma proof (A : Finset ℤ) (hA : A.Nonempty) :
    2 * A.card - 1 ≤ (A + A).card ∧ 2 * (A + A).card ≤ A.card * (A.card + 1) := by
  have hpos : 0 < A.card := hA.card_pos
  constructor
  · let a0 := A.min' hA
    let a1 := A.max' hA
    have ha0 : a0 ∈ A := Finset.min'_mem A hA
    have ha1 : a1 ∈ A := Finset.max'_mem A hA
    let S1 : Finset ℤ := A.image (fun x => a0 + x)
    let S2 : Finset ℤ := (A.erase a0).image (fun x => x + a1)
    have hS1 : S1 ⊆ A + A := fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.add_mem_add ha0 hx
    have hS2 : S2 ⊆ A + A := fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.add_mem_add (Finset.mem_of_mem_erase hx) ha1
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hz2
      have hya : y ≠ a0 := (Finset.mem_erase.mp hy).1
      have hyl : a0 < y := lt_of_le_of_ne (Finset.min'_le A y (Finset.mem_of_mem_erase hy)) hya.symm
      have hxu : x ≤ a1 := Finset.le_max' A x hx
      omega
    have hc1 : S1.card = A.card := Finset.card_image_of_injective A (fun _ _ h => by omega)
    have hc2 : S2.card = A.card - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_erase_of_mem ha0]
    have hle : (S1 ∪ S2).card ≤ (A + A).card := Finset.card_le_card (Finset.union_subset hS1 hS2)
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hle
    omega
  · let P : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)
    let Q : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p => p.2 < p.1)
    let D : Finset (ℤ × ℤ) := A.image (fun x => (x, x))
    have hsub : A + A ⊆ P.image (fun p => p.1 + p.2) := fun z hz => by
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
      by_cases hxy : x ≤ y
      · exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, by omega⟩, by omega⟩
    have hPQ : P.card + Q.card = A.card * A.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
      have hun : P ∪ Q = A ×ˢ A := by
        ext p; simp only [P, Q, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun h => if hle : p.1 ≤ p.2 then Or.inl ⟨h, hle⟩ else Or.inr ⟨h, by omega⟩⟩
      rw [hun, Finset.card_product]
    have hPEq : P.card = Q.card + D.card := by
      let Qs : Finset (ℤ × ℤ) := Q.image (fun p => (p.2, p.1))
      have hdisj : Disjoint Qs D := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hp2
        have := (Finset.mem_filter.mp hq).2; have := (Prod.mk.inj hx).1; have := (Prod.mk.inj hx).2; omega
      have hE : Qs ∪ D = P := by
        ext p; simp only [Finset.mem_union, Qs, D, Finset.mem_image, P, Q, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro (⟨q, ⟨⟨h1, h2⟩, hlt⟩, rfl⟩ | ⟨x, hx, rfl⟩)
          · exact ⟨⟨h2, h1⟩, by omega⟩
          · exact ⟨⟨hx, hx⟩, le_rfl⟩
        · rintro ⟨⟨h1, h2⟩, hle⟩
          by_cases heq : p.1 = p.2
          · right; exact ⟨p.1, h1, by ext <;> [rfl; exact heq]⟩
          · left; exact ⟨(p.2, p.1), ⟨⟨h2, h1⟩, by omega⟩, by ext <;> rfl⟩
      rw [← hE, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective Q (fun ⟨a, b⟩ ⟨c, d⟩ h => by
        simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)]
    have hcD : D.card = A.card := Finset.card_image_of_injective A (fun _ _ h => (Prod.mk.inj h).1)
    have hAA : (A + A).card ≤ P.card := le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have h2 : A.card * (A.card + 1) = A.card * A.card + A.card := by ring
    omega

end OMA.P_mo_59432

theorem OMA.solution : type_of% @OMA.S_mo_59432.main :=
  OMA.P_mo_59432.proof
