import OMAStatements.S_mo_291012

namespace OMA.P_mo_291012

open OMA.S_mo_291012

private def rCount (f : Fin 2 → Fin 3 → Fin 2) (i : Fin 2) : ℕ :=
  (if f i 0 = 1 then 1 else 0) + (if f i 1 = 1 then 1 else 0) + (if f i 2 = 1 then 1 else 0)

private def bothCount (f : Fin 2 → Fin 3 → Fin 2) : ℕ :=
  (if f 0 0 = 1 ∧ f 1 0 = 1 then 1 else 0) +
  (if f 0 1 = 1 ∧ f 1 1 = 1 then 1 else 0) +
  (if f 0 2 = 1 ∧ f 1 2 = 1 then 1 else 0)

private def inv (f : Fin 2 → Fin 3 → Fin 2) : ℕ × ℕ × ℕ :=
  (min (rCount f 0) (rCount f 1), max (rCount f 0) (rCount f 1), bothCount f)

private def S13 : Finset (ℕ × ℕ × ℕ) :=
  {(0,0,0),(0,1,0),(0,2,0),(0,3,0),(1,1,0),(1,1,1),(1,2,0),(1,2,1),(1,3,1),(2,2,1),(2,2,2),(2,3,2),(3,3,3)}

private lemma rCount_perm_col (f : Fin 2 → Fin 3 → Fin 2) (τ : Equiv.Perm (Fin 3)) (i : Fin 2) :
    rCount (fun r c => f r (τ c)) i = rCount f i := by
  have heq : ∀ g : Fin 2 → Fin 3 → Fin 2, rCount g i = ∑ j : Fin 3, (if g i j = 1 then 1 else 0) :=
    fun g => by rw [Fin.sum_univ_three]; simp [rCount, add_assoc]
  rw [heq, heq]
  exact Equiv.sum_comp τ (fun j => if f i j = 1 then 1 else 0)

private lemma bothCount_perm_col (f : Fin 2 → Fin 3 → Fin 2) (τ : Equiv.Perm (Fin 3)) :
    bothCount (fun r c => f r (τ c)) = bothCount f := by
  have heq : ∀ g : Fin 2 → Fin 3 → Fin 2,
      bothCount g = ∑ j : Fin 3, (if g 0 j = 1 ∧ g 1 j = 1 then 1 else 0) :=
    fun g => by rw [Fin.sum_univ_three]; simp [bothCount, add_assoc]
  rw [heq, heq]
  exact Equiv.sum_comp τ (fun j => if f 0 j = 1 ∧ f 1 j = 1 then 1 else 0)

private lemma perm2_cases (σ : Equiv.Perm (Fin 2)) :
    (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  have hne : σ 0 ≠ σ 1 := fun e => absurd (σ.injective e) (by decide)
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by intro x; fin_cases x <;> decide
  rcases h2 (σ 0) with h0 | h0 <;> rcases h2 (σ 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (h0.trans h1.symm) hne

private lemma inv_eq_of_rel {f g : Fin 2 → Fin 3 → Fin 2} (h : (gridSetoid 2 3 2).r f g) :
    inv f = inv g := by
  obtain ⟨σ, τ, hστ⟩ := h
  have hg : ∀ i j, g i j = f (σ⁻¹ i) (τ⁻¹ j) := fun i j => by simpa using hστ (σ⁻¹ i) (τ⁻¹ j)
  have hrc : ∀ i, rCount g i = rCount f (σ⁻¹ i) := by
    intro i
    have : rCount g i = rCount (fun r c => f (σ⁻¹ r) (τ⁻¹ c)) i := by
      simp only [rCount, hg]
    rw [this]
    exact rCount_perm_col (fun r c => f (σ⁻¹ r) c) τ⁻¹ i
  have hboth : bothCount g = bothCount f := by
    have h1 : bothCount g = bothCount (fun r c => f (σ⁻¹ r) (τ⁻¹ c)) := by
      simp only [bothCount, hg]
    rw [h1, bothCount_perm_col (fun r c => f (σ⁻¹ r) c) τ⁻¹]
    rcases perm2_cases σ⁻¹ with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · simp only [bothCount, e0, e1]
    · simp only [bothCount, e0, e1, and_comm]
  simp only [inv, hrc, hboth]
  rcases perm2_cases σ⁻¹ with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · simp [e0, e1]
  · simp [e0, e1, min_comm, max_comm]

private def repOf (t : ℕ × ℕ × ℕ) : Fin 2 → Fin 3 → Fin 2 :=
  let (r0, r1, b) := t
  fun i j =>
    if i = 0 then (if j.val < r0 then 1 else 0)
    else (if j.val < b ∨ (r0 ≤ j.val ∧ j.val < r0 + r1 - b) then 1 else 0)

private lemma col_perm_eq (f g : Fin 2 → Fin 3 → Fin 2)
    (h0 : rCount f 0 = rCount g 0) (h1 : rCount f 1 = rCount g 1)
    (hb : bothCount f = bothCount g) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ i j, g i (τ j) = f i j := by
  -- Encode a column as a pair of booleans (f 0 j, f 1 j); count each of the 4 column types!
  let col (u : Fin 2 → Fin 3 → Fin 2) (j : Fin 3) : Fin 2 × Fin 2 := (u 0 j, u 1 j)
  have hcnt : ∀ (u : Fin 2 → Fin 3 → Fin 2) (c : Fin 2 × Fin 2),
      (Finset.univ.filter fun j : Fin 3 => col u j = c).card =
        match c with
        | (1, 1) => bothCount u
        | (1, 0) => rCount u 0 - bothCount u
        | (0, 1) => rCount u 1 - bothCount u
        | (0, 0) => 3 + bothCount u - rCount u 0 - rCount u 1 := by
    intro u c
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by intro x; fin_cases x <;> decide
    -- Direct calculation over the 3 columns j = 0, 1, 2
    rcases hfin2 (u 0 0) with a0 | a0 <;> rcases hfin2 (u 1 0) with b0 | b0 <;>
    rcases hfin2 (u 0 1) with a1 | a1 <;> rcases hfin2 (u 1 1) with b1 | b1 <;>
    rcases hfin2 (u 0 2) with a2 | a2 <;> rcases hfin2 (u 1 2) with b2 | b2 <;>
    cases c with | mk c0 c1 =>
    rcases hfin2 c0 with hc0 | hc0 <;> rcases hfin2 c1 with hc1 | hc1 <;>
    subst hc0 <;> subst hc1 <;>
    (rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_three]
     simp [col, rCount, bothCount, a0, b0, a1, b1, a2, b2]
     try omega)
  -- Two functions Fin 3 → α with equal fiber cardinalities differ by a permutation of Fin 3
  have hfib : ∀ c : Fin 2 × Fin 2,
      (Finset.univ.filter fun j : Fin 3 => col f j = c).card =
      (Finset.univ.filter fun j : Fin 3 => col g j = c).card := by
    intro c; rw [hcnt f c, hcnt g c, h0, h1, hb]
  -- Use Equiv.Perm via bijection on each of the 4 fibers
  let e := fun c : Fin 2 × Fin 2 =>
    Fintype.equivOfCardEq (show Fintype.card {j : Fin 3 // col f j = c} =
      Fintype.card {j : Fin 3 // col g j = c} by
        simpa [Fintype.card_subtype] using hfib c)
  have hsymm_eq : ∀ (c1 c2 : Fin 2 × Fin 2) (_ : c1 = c2) (x : Fin 3)
      (h1 : col g x = c1) (h2 : col g x = c2),
      ((e c1).symm ⟨x, h1⟩).val = ((e c2).symm ⟨x, h2⟩).val := by
    rintro c1 _ rfl x _ _; rfl
  have hfwd_eq : ∀ (c1 c2 : Fin 2 × Fin 2) (_ : c1 = c2) (x : Fin 3)
      (h1 : col f x = c1) (h2 : col f x = c2),
      (e c1 ⟨x, h1⟩).val = (e c2 ⟨x, h2⟩).val := by
    rintro c1 _ rfl x _ _; rfl
  let τ : Equiv.Perm (Fin 3) :=
    { toFun := fun j => (e (col f j) ⟨j, rfl⟩).val
      invFun := fun j => ((e (col g j)).symm ⟨j, rfl⟩).val
      left_inv := fun j => by
        have hcol : col g (e (col f j) ⟨j, rfl⟩).val = col f j := (e (col f j) ⟨j, rfl⟩).property
        exact (hsymm_eq _ _ hcol _ rfl hcol).trans
          (congrArg Subtype.val ((e (col f j)).symm_apply_apply ⟨j, rfl⟩))
      right_inv := fun j => by
        have hcol : col f ((e (col g j)).symm ⟨j, rfl⟩).val = col g j := ((e (col g j)).symm ⟨j, rfl⟩).property
        exact (hfwd_eq _ _ hcol _ rfl hcol).trans
          (congrArg Subtype.val ((e (col g j)).apply_symm_apply ⟨j, rfl⟩)) }
  refine ⟨τ, fun i j => ?_⟩
  have hcol : col g (τ j) = col f j := (e (col f j) ⟨j, rfl⟩).property
  fin_cases i
  · exact congrArg Prod.fst hcol
  · exact congrArg Prod.snd hcol

private lemma inv_mem (f : Fin 2 → Fin 3 → Fin 2) : inv f ∈ S13 := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by intro x; fin_cases x <;> decide
  rcases hfin2 (f 0 0) with a0 | a0 <;> rcases hfin2 (f 1 0) with b0 | b0 <;>
  rcases hfin2 (f 0 1) with a1 | a1 <;> rcases hfin2 (f 1 1) with b1 | b1 <;>
  rcases hfin2 (f 0 2) with a2 | a2 <;> rcases hfin2 (f 1 2) with b2 | b2 <;>
  simp [inv, rCount, bothCount, S13, a0, b0, a1, b1, a2, b2]

private lemma inv_surj : ∀ t ∈ S13, ∃ f : Fin 2 → Fin 3 → Fin 2, inv f = t := by
  intro t ht
  refine ⟨repOf t, ?_⟩
  simp only [S13, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp [inv, rCount, bothCount, repOf]

private lemma rel_of_inv_eq {f g : Fin 2 → Fin 3 → Fin 2} (h : inv f = inv g) :
    (gridSetoid 2 3 2).r f g := by
  have norm_row : ∀ u : Fin 2 → Fin 3 → Fin 2,
      ∃ σ : Equiv.Perm (Fin 2),
        rCount (fun i j => u (σ i) j) 0 = min (rCount u 0) (rCount u 1) ∧
        rCount (fun i j => u (σ i) j) 1 = max (rCount u 0) (rCount u 1) ∧
        bothCount (fun i j => u (σ i) j) = bothCount u := by
    intro u
    by_cases hle : rCount u 0 ≤ rCount u 1
    · exact ⟨1, (min_eq_left hle).symm, (max_eq_right hle).symm, rfl⟩
    · refine ⟨Equiv.swap 0 1, ?_, ?_, ?_⟩
      · change rCount u 1 = min (rCount u 0) (rCount u 1); omega
      · change rCount u 0 = max (rCount u 0) (rCount u 1); omega
      · simp [bothCount, and_comm]
  obtain ⟨σf, hf0, hf1, hfb⟩ := norm_row f
  obtain ⟨σg, hg0, hg1, hgb⟩ := norm_row g
  have hmin : min (rCount f 0) (rCount f 1) = min (rCount g 0) (rCount g 1) := congrArg Prod.fst h
  have hmax : max (rCount f 0) (rCount f 1) = max (rCount g 0) (rCount g 1) := congrArg (fun t => t.2.1) h
  have hb : bothCount f = bothCount g := congrArg (fun t => t.2.2) h
  obtain ⟨τ, hτ⟩ := col_perm_eq (fun i j => f (σf i) j) (fun i j => g (σg i) j)
    (by rw [hf0, hg0, hmin]) (by rw [hf1, hg1, hmax]) (by rw [hfb, hgb, hb])
  refine ⟨σg * σf⁻¹, τ, ?_⟩
  intro i j
  have := hτ (σf⁻¹ i) j
  simpa [Equiv.Perm.mul_apply] using this

private lemma proof :
    Nat.card (Quotient (gridSetoid 2 3 2)) = 13 ∧
    ((1 : ℚ) / 12 * 2 ^ 6 + 1 / 4 * 2 ^ 4 + 1 / 3 * 2 ^ 3 + 1 / 6 * 2 ^ 2 + 1 / 6 * 2 = 13) := by
  constructor
  · let e : Quotient (gridSetoid 2 3 2) ≃ {t : ℕ × ℕ × ℕ // t ∈ S13} :=
      { toFun := Quotient.lift (fun f => ⟨inv f, inv_mem f⟩) (fun _ _ h => Subtype.ext (inv_eq_of_rel h))
        invFun := fun t => Quotient.mk _ (Classical.choose (inv_surj t.val t.property))
        left_inv := by
          intro q
          refine Quotient.inductionOn q fun f => ?_
          apply Quotient.sound
          exact rel_of_inv_eq (Classical.choose_spec (inv_surj (inv f) (inv_mem f)))
        right_inv := fun t => Subtype.ext (Classical.choose_spec (inv_surj t.val t.property)) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    decide
  · norm_num

end OMA.P_mo_291012

theorem OMA.solution : type_of% @OMA.S_mo_291012.main :=
  OMA.P_mo_291012.proof
