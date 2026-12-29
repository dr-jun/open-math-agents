import OMAStatements.S_mo_236203

namespace OMA.P_mo_236203

private lemma pos_pos_eq_card_values (f : ℕ → ℕ) (n : ℕ) :
    OMA.S_mo_236203.Pos f n = ((Finset.Icc 1 n).filter (fun x => f x = f n)).card := rfl

private lemma proof (f : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_mo_236203.Pos (OMA.S_mo_236203.Pos (OMA.S_mo_236203.Pos f)) n =
      OMA.S_mo_236203.Pos f n := by
  let P := OMA.S_mo_236203.Pos
  let cnt (m v : ℕ) : ℕ := ((Finset.Icc 1 m).filter (fun x => f x = v)).card
  let A (m k : ℕ) : Finset ℕ := ((Finset.Icc 1 m).image f).filter (fun v => k ≤ cnt m v)
  have hbij : ∀ m k : ℕ, 1 ≤ k →
      ((Finset.Icc 1 m).filter (fun x => P f x = k)).card = (A m k).card := by
    intro m k hk
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hxI := Finset.mem_Icc.mp hx'.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hx'.1, ?_⟩
      rw [← hx'.2]
      exact Finset.card_le_card (fun y hy => by
        have hy' := Finset.mem_filter.mp hy
        have hyI := Finset.mem_Icc.mp hy'.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hyI.1, le_trans hyI.2 hxI.2⟩, hy'.2⟩)
    · intro x1 hx1 x2 hx2 hfeq
      have h1 := Finset.mem_filter.mp hx1
      have h2 := Finset.mem_filter.mp hx2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hss : (Finset.Icc 1 x1).filter (fun y => f y = f x1) ⊂
            (Finset.Icc 1 x2).filter (fun y => f y = f x2) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h2.1).1, le_rfl⟩, rfl⟩, ?_⟩
            intro hm
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
            omega
          · intro y hy
            have hy' := Finset.mem_filter.mp hy
            have hyI := Finset.mem_Icc.mp hy'.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hyI.1, le_trans hyI.2 (le_of_lt hlt)⟩, hy'.2.trans hfeq⟩
        have := Finset.card_lt_card hss
        have c1 : ((Finset.Icc 1 x1).filter (fun y => f y = f x1)).card = k := h1.2
        have c2 : ((Finset.Icc 1 x2).filter (fun y => f y = f x2)).card = k := h2.2
        omega
      · have hss : (Finset.Icc 1 x2).filter (fun y => f y = f x2) ⊂
            (Finset.Icc 1 x1).filter (fun y => f y = f x1) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1.1).1, le_rfl⟩, rfl⟩, ?_⟩
            intro hm
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
            omega
          · intro y hy
            have hy' := Finset.mem_filter.mp hy
            have hyI := Finset.mem_Icc.mp hy'.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hyI.1, le_trans hyI.2 (le_of_lt hgt)⟩, hy'.2.trans hfeq.symm⟩
        have := Finset.card_lt_card hss
        have c1 : ((Finset.Icc 1 x1).filter (fun y => f y = f x1)).card = k := h1.2
        have c2 : ((Finset.Icc 1 x2).filter (fun y => f y = f x2)).card = k := h2.2
        omega
    · intro v hv
      have hv' := Finset.mem_filter.mp hv
      let S := (Finset.Icc 1 m).filter (fun x => f x = v)
      have hkS : k ≤ S.card := hv'.2
      have hne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hkS)
      -- pick the k-th smallest element of S using orderEmbOfFin
      let e := S.orderEmbOfFin rfl
      let idx : Fin S.card := ⟨k - 1, by omega⟩
      let x := e idx
      have hxS : x ∈ S := Finset.orderEmbOfFin_mem S rfl idx
      have hxI : x ∈ Finset.Icc 1 m := (Finset.mem_filter.mp hxS).1
      have hfx : f x = v := (Finset.mem_filter.mp hxS).2
      refine ⟨x, Finset.mem_filter.mpr ⟨hxI, ?_⟩, hfx⟩
      have heq_set : (Finset.Icc 1 x).filter (fun y => f y = f x) =
          (Finset.univ.filter (fun j : Fin S.card => j.val ≤ k - 1)).image e := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hy1, hyx⟩, hfy⟩
          have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, le_trans hyx (Finset.mem_Icc.mp hxI).2⟩, hfy.trans hfx⟩
          have hrange : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin S rfl]; exact hyS
          obtain ⟨j, rfl⟩ := hrange
          refine ⟨j, ?_, rfl⟩
          have hle : e j ≤ e idx := hyx
          exact Fin.le_iff_val_le_val.mp (e.le_iff_le.mp hle)
        · rintro ⟨j, hj, rfl⟩
          have hjS : e j ∈ S := Finset.orderEmbOfFin_mem S rfl j
          have hj' := Finset.mem_filter.mp hjS
          have hjI := Finset.mem_Icc.mp hj'.1
          have hle : e j ≤ e idx := e.monotone (Fin.le_iff_val_le_val.mpr hj)
          exact ⟨⟨hjI.1, hle⟩, hj'.2.trans hfx.symm⟩
      change ((Finset.Icc 1 x).filter (fun y => f y = f x)).card = k
      rw [heq_set, Finset.card_image_of_injective _ e.injective]
      have hcard_fin : (Finset.univ.filter (fun j : Fin S.card => j.val ≤ k - 1)).card = k := by
        rw [show (Finset.univ.filter (fun j : Fin S.card => j.val ≤ k - 1)).card =
          (Finset.range k).card from by
            apply Finset.card_bij (fun j _ => j.val)
            · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
            · intro j1 _ j2 _ h; exact Fin.ext h
            · intro t ht; have ht' := Finset.mem_range.mp ht; exact ⟨⟨t, lt_of_lt_of_le ht' hkS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_sub_one_of_lt ht'⟩, rfl⟩]
        simp
      exact hcard_fin
  have hPpos : ∀ m : ℕ, 1 ≤ m → 1 ≤ P f m := fun m hm =>
    Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, rfl⟩⟩
  let r := P f n
  have hr : 1 ≤ r := hPpos n hn
  let c := P (P f) n
  have hcr : c = (A n r).card := hbij n r hr
  have hc : 1 ≤ c := by
    rw [hcr]
    exact Finset.card_pos.mpr ⟨f n, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩), le_rfl⟩⟩
  -- Now apply hbij to (P f) at (n, c)!
  let B := ((Finset.Icc 1 n).image (P f)).filter (fun k => c ≤ ((Finset.Icc 1 n).filter (fun x => P f x = k)).card)
  have hB_eq : B = Finset.Icc 1 r := by
    ext k
    simp only [B, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨x, ⟨hx1, hxn⟩, hxk⟩, hck⟩
      have hk1 : 1 ≤ k := hxk ▸ hPpos x hx1
      refine ⟨hk1, ?_⟩
      by_contra hgt
      push_neg at hgt
      rw [hbij n k hk1, hcr] at hck
      have hss : A n k ⊂ A n r := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨f n, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩), le_rfl⟩, ?_⟩
          intro hm
          have hge : k ≤ cnt n (f n) := (Finset.mem_filter.mp hm).2
          have : cnt n (f n) = r := rfl
          omega
        · intro v hv
          have hv' := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hv'.1, le_trans (le_of_lt hgt) hv'.2⟩
      exact absurd (Finset.card_lt_card hss) (not_lt.mpr hck)
    · rintro ⟨hk1, hkr⟩
      have hAr : c ≤ (A n k).card := by
        rw [hcr]
        exact Finset.card_le_card (fun v hv => by
          have hv' := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hv'.1, le_trans hkr hv'.2⟩)
      have hmem_fn : f n ∈ A n k := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩), hkr⟩
      -- find x in [1..n] with P f x = k using surjectivity from hbij proof
      let S := (Finset.Icc 1 n).filter (fun x => f x = f n)
      have hkS : k ≤ S.card := hkr
      let e := S.orderEmbOfFin rfl
      let x := e ⟨k - 1, by omega⟩
      have hxS : x ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨k - 1, by omega⟩
      have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hxS).1
      have hfx : f x = f n := (Finset.mem_filter.mp hxS).2
      have hPx : P f x = k := by
        have heq_set : (Finset.Icc 1 x).filter (fun y => f y = f x) =
            (Finset.univ.filter (fun j : Fin S.card => j.val ≤ k - 1)).image e := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hy1, hyx⟩, hfy⟩
            have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, le_trans hyx hxI.2⟩, hfy.trans hfx⟩
            have hrng : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin S rfl]; exact hyS
            obtain ⟨j, rfl⟩ := hrng
            exact ⟨j, Fin.le_iff_val_le_val.mp (e.le_iff_le.mp hyx), rfl⟩
          · rintro ⟨j, hj, rfl⟩
            have hjS : e j ∈ S := Finset.orderEmbOfFin_mem S rfl j
            have hj' := Finset.mem_filter.mp hjS
            exact ⟨⟨(Finset.mem_Icc.mp hj'.1).1, e.monotone (Fin.le_iff_val_le_val.mpr hj)⟩, hj'.2.trans hfx.symm⟩
        change ((Finset.Icc 1 x).filter (fun y => f y = f x)).card = k
        rw [heq_set, Finset.card_image_of_injective _ e.injective]
        rw [show (Finset.univ.filter (fun j : Fin S.card => j.val ≤ k - 1)).card = (Finset.range k).card from by
          apply Finset.card_bij (fun j _ => j.val)
          · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
          · intro j1 _ j2 _ h; exact Fin.ext h
          · intro t ht; have ht' := Finset.mem_range.mp ht; exact ⟨⟨t, lt_of_lt_of_le ht' hkr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_sub_one_of_lt ht'⟩, rfl⟩]
        simp
      refine ⟨⟨x, hxI, hPx⟩, ?_⟩
      rwa [hbij n k hk1]
  have hbij2 : P (P (P f)) n = B.card := by
    have := Finset.card_bij (s := (Finset.Icc 1 n).filter (fun x => P (P f) x = c)) (t := B) (fun x _ => P f x)
      (fun x hx => by
        have hx' := Finset.mem_filter.mp hx
        have hxI := Finset.mem_Icc.mp hx'.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem (P f) hx'.1, ?_⟩
        rw [← hx'.2]
        exact Finset.card_le_card (fun y hy => by
          have hy' := Finset.mem_filter.mp hy
          have hyI := Finset.mem_Icc.mp hy'.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hyI.1, le_trans hyI.2 hxI.2⟩, hy'.2⟩))
      (fun x1 hx1 x2 hx2 heq => by
        have h1 := Finset.mem_filter.mp hx1
        have h2 := Finset.mem_filter.mp hx2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hss : (Finset.Icc 1 x1).filter (fun y => P f y = P f x1) ⊂
              (Finset.Icc 1 x2).filter (fun y => P f y = P f x2) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨x2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h2.1).1, le_rfl⟩, rfl⟩,
                fun hm => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2; omega⟩
            · intro y hy
              have hy' := Finset.mem_filter.mp hy
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy'.1).1, le_trans (Finset.mem_Icc.mp hy'.1).2 (le_of_lt hlt)⟩, hy'.2.trans heq⟩
          have := Finset.card_lt_card hss
          have c1 : ((Finset.Icc 1 x1).filter (fun y => P f y = P f x1)).card = c := h1.2
          have c2 : ((Finset.Icc 1 x2).filter (fun y => P f y = P f x2)).card = c := h2.2
          omega
        · have hss : (Finset.Icc 1 x2).filter (fun y => P f y = P f x2) ⊂
              (Finset.Icc 1 x1).filter (fun y => P f y = P f x1) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨x1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1.1).1, le_rfl⟩, rfl⟩,
                fun hm => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2; omega⟩
            · intro y hy
              have hy' := Finset.mem_filter.mp hy
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy'.1).1, le_trans (Finset.mem_Icc.mp hy'.1).2 (le_of_lt hgt)⟩, hy'.2.trans heq.symm⟩
          have := Finset.card_lt_card hss
          have c1 : ((Finset.Icc 1 x1).filter (fun y => P f y = P f x1)).card = c := h1.2
          have c2 : ((Finset.Icc 1 x2).filter (fun y => P f y = P f x2)).card = c := h2.2
          omega)
      (fun k hk => by
        let S := (Finset.Icc 1 n).filter (fun x => P f x = k)
        have hcS : c ≤ S.card := (Finset.mem_filter.mp hk).2
        let e := S.orderEmbOfFin rfl
        let x := e ⟨c - 1, by omega⟩
        have hxS : x ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨c - 1, by omega⟩
        have hxI := (Finset.mem_filter.mp hxS).1
        have hPx : P f x = k := (Finset.mem_filter.mp hxS).2
        refine ⟨x, Finset.mem_filter.mpr ⟨hxI, ?_⟩, hPx⟩
        have heq_set : (Finset.Icc 1 x).filter (fun y => P f y = P f x) =
            (Finset.univ.filter (fun j : Fin S.card => j.val ≤ c - 1)).image e := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hy1, hyx⟩, hfy⟩
            have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, le_trans hyx (Finset.mem_Icc.mp hxI).2⟩, hfy.trans hPx⟩
            have hrng : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin S rfl]; exact hyS
            obtain ⟨j, rfl⟩ := hrng
            exact ⟨j, Fin.le_iff_val_le_val.mp (e.le_iff_le.mp hyx), rfl⟩
          · rintro ⟨j, hj, rfl⟩
            have hjS : e j ∈ S := Finset.orderEmbOfFin_mem S rfl j
            have hj' := Finset.mem_filter.mp hjS
            exact ⟨⟨(Finset.mem_Icc.mp hj'.1).1, e.monotone (Fin.le_iff_val_le_val.mpr hj)⟩, hj'.2.trans hPx.symm⟩
        change ((Finset.Icc 1 x).filter (fun y => P f y = P f x)).card = c
        rw [heq_set, Finset.card_image_of_injective _ e.injective]
        rw [show (Finset.univ.filter (fun j : Fin S.card => j.val ≤ c - 1)).card = (Finset.range c).card from by
          apply Finset.card_bij (fun j _ => j.val)
          · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
          · intro j1 _ j2 _ h; exact Fin.ext h
          · intro t ht; have ht' := Finset.mem_range.mp ht; exact ⟨⟨t, lt_of_lt_of_le ht' hcS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_sub_one_of_lt ht'⟩, rfl⟩]
        simp)
    exact this
  have hfin : P (P (P f)) n = r := by rw [hbij2, hB_eq, Nat.card_Icc]; omega
  exact hfin

end OMA.P_mo_236203

theorem OMA.solution : type_of% @OMA.S_mo_236203.main :=
  OMA.P_mo_236203.proof
