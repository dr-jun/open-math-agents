import OMAStatements.S_mo_209368

namespace OMA.P_mo_209368

open OMA.S_mo_209368

private lemma card_pair_map {n : ℕ} (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a = c ∧ σ b = d).card =
      Nat.factorial (n - 2) := by
  let S := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a = c ∧ σ b = d
  let T : Finset (Equiv.Perm {x : Fin n // x ≠ a ∧ x ≠ b}) := Finset.univ
  have h1 : ∃ σ0 : Equiv.Perm (Fin n), σ0 a = c ∧ σ0 b = d := by
    let t1 : Equiv.Perm (Fin n) := Equiv.swap a c
    let b' := t1 b
    have hb'_ne_c : b' ≠ c := by
      intro h; exact hab (t1.injective (by simpa [t1] using h.symm))
    let t2 : Equiv.Perm (Fin n) := Equiv.swap b' d
    refine ⟨t2 * t1, ?_, ?_⟩
    · change t2 (t1 a) = c
      have ha : t1 a = c := Equiv.swap_apply_left a c
      rw [ha]
      exact Equiv.swap_apply_of_ne_of_ne hb'_ne_c.symm hcd
    · change t2 (t1 b) = d
      exact Equiv.swap_apply_left b' d
  obtain ⟨σ0, hσ0a, hσ0b⟩ := h1
  have hcard_fix : S.card = (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => τ a = a ∧ τ b = b).card := by
    refine Finset.card_bij (fun σ _ => σ0⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · change σ0⁻¹ (σ a) = a; rw [ha, ← hσ0a]; simp
      · change σ0⁻¹ (σ b) = b; rw [hb, ← hσ0b]; simp
    · intro σ1 _ σ2 _ heq; exact mul_left_cancel heq
    · intro τ hτ
      obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hτ).2
      refine ⟨σ0 * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
      · change σ0 (τ a) = c; rw [ha, hσ0a]
      · change σ0 (τ b) = d; rw [hb, hσ0b]
  let F := Finset.univ.filter fun τ : Equiv.Perm (Fin n) => τ a = a ∧ τ b = b
  have hcard_sub : F.card = Fintype.card (Equiv.Perm {x : Fin n // x ≠ a ∧ x ≠ b}) := by
    have hbij : F.card = T.card := by
      refine Finset.card_bij
        (fun τ hτ =>
          { toFun := fun x => ⟨τ x.val,
              fun e => x.2.1 (τ.injective (e.trans (Finset.mem_filter.mp hτ).2.1.symm)),
              fun e => x.2.2 (τ.injective (e.trans (Finset.mem_filter.mp hτ).2.2.symm))⟩
            invFun := fun x => ⟨τ⁻¹ x.val,
              fun e => x.2.1 (by have := congrArg τ e; simpa [(Finset.mem_filter.mp hτ).2.1] using this),
              fun e => x.2.2 (by have := congrArg τ e; simpa [(Finset.mem_filter.mp hτ).2.2] using this)⟩
            left_inv := fun x => Subtype.ext (τ.symm_apply_apply x.val)
            right_inv := fun x => Subtype.ext (τ.apply_symm_apply x.val) })
        (fun _ _ => Finset.mem_univ _)
        (fun τ1 h1 τ2 h2 heq => by
          obtain ⟨ha1, hb1⟩ := (Finset.mem_filter.mp h1).2
          obtain ⟨ha2, hb2⟩ := (Finset.mem_filter.mp h2).2
          ext x
          by_cases hxa : x = a
          · subst hxa; rw [ha1, ha2]
          · by_cases hxb : x = b
            · subst hxb; rw [hb1, hb2]
            · exact congrArg (fun e : Equiv.Perm {y : Fin n // y ≠ a ∧ y ≠ b} => (e ⟨x, hxa, hxb⟩).val.val) heq)
        (fun ρ _ => by
          let τ : Equiv.Perm (Fin n) :=
            { toFun := fun x => if hx : x ≠ a ∧ x ≠ b then (ρ ⟨x, hx⟩).val else x
              invFun := fun x => if hx : x ≠ a ∧ x ≠ b then (ρ⁻¹ ⟨x, hx⟩).val else x
              left_inv := fun x => by
                by_cases hx : x ≠ a ∧ x ≠ b
                · simp only [dif_pos hx, dif_pos (ρ ⟨x, hx⟩).2]
                  exact congrArg Subtype.val (ρ.symm_apply_apply ⟨x, hx⟩)
                · simp [dif_neg hx]
              right_inv := fun x => by
                by_cases hx : x ≠ a ∧ x ≠ b
                · simp only [dif_pos hx, dif_pos (ρ⁻¹ ⟨x, hx⟩).2]
                  exact congrArg Subtype.val (ρ.apply_symm_apply ⟨x, hx⟩)
                · simp [dif_neg hx] }
          refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · show τ a = a; simp [τ]
          · show τ b = b; simp [τ]
          · apply Equiv.ext; rintro ⟨x, hx⟩; apply Subtype.ext; change (if h : x ≠ a ∧ x ≠ b then (ρ ⟨x, h⟩).val else x) = (ρ ⟨x, hx⟩).val; simp [dif_pos hx])
    simpa [T] using hbij
  have hsub_card : Fintype.card {x : Fin n // x ≠ a ∧ x ≠ b} = n - 2 := by
    have hset : (Finset.univ.filter fun x : Fin n => x ≠ a ∧ x ≠ b) = (Finset.univ.erase a).erase b := by
      ext x; simp [and_comm]
    rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hcard_fix, hcard_sub, Fintype.card_perm, hsub_card]

private lemma edges_card (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1.val + 1 = p.2.val).card = n - 1 := by
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1.val + 1 = p.2.val
  let R : Finset (Fin (n - 1)) := Finset.univ
  have hbij : E.card = R.card := by
    refine Finset.card_bij (fun p hp =>
      have h : p.1.val + 1 = p.2.val := (Finset.mem_filter.mp hp).2
      ⟨p.1.val, by have := p.2.isLt; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun p1 hp1 p2 hp2 heq => by
        have h1 : p1.1.val + 1 = p1.2.val := (Finset.mem_filter.mp hp1).2
        have h2 : p2.1.val + 1 = p2.2.val := (Finset.mem_filter.mp hp2).2
        have hv : p1.1.val = p2.1.val := congrArg (fun x : Fin (n - 1) => x.val) heq
        exact Prod.ext (Fin.ext hv) (Fin.ext (by omega)))
      (fun i _ => ⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Fin.ext rfl⟩)
  simpa [R] using hbij

private lemma proof : ∀ n : ℕ, 1 ≤ n → n ≤ 7 →
    ∑ σ : Equiv.Perm (Fin n), preserved σ = 2 * (n - 1) * Nat.factorial (n - 1) := by
  intro n hn _
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1.val + 1 = p.2.val
  have hswap : ∑ σ : Equiv.Perm (Fin n), preserved σ =
      ∑ p ∈ E, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        (σ p.1).val + 1 = (σ p.2).val ∨ (σ p.2).val + 1 = (σ p.1).val).card := by
    calc ∑ σ : Equiv.Perm (Fin n), preserved σ
        = ∑ σ : Equiv.Perm (Fin n), ∑ p ∈ E,
            (if (σ p.1).val + 1 = (σ p.2).val ∨ (σ p.2).val + 1 = (σ p.1).val then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [preserved, Finset.card_eq_sum_ones, ← Finset.sum_filter]
          congr 1; ext p; simp [E]
      _ = ∑ p ∈ E, ∑ σ : Equiv.Perm (Fin n),
            (if (σ p.1).val + 1 = (σ p.2).val ∨ (σ p.2).val + 1 = (σ p.1).val then (1 : ℕ) else 0) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hswap]
  have hterm : ∀ p ∈ E,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        (σ p.1).val + 1 = (σ p.2).val ∨ (σ p.2).val + 1 = (σ p.1).val).card =
      2 * Nat.factorial (n - 1) := by
    intro p hp
    have hpe : p.1.val + 1 = p.2.val := (Finset.mem_filter.mp hp).2
    have hpne : p.1 ≠ p.2 := fun e => by have := congrArg Fin.val e; omega
    let F1 := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (σ p.1).val + 1 = (σ p.2).val
    let F2 := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (σ p.2).val + 1 = (σ p.1).val
    have hunion : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        (σ p.1).val + 1 = (σ p.2).val ∨ (σ p.2).val + 1 = (σ p.1).val) = F1 ∪ F2 := by
      ext σ; simp [F1, F2]
    have hdisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      intro σ h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      omega
    have hF1 : F1.card = (n - 1) * Nat.factorial (n - 2) := by
      have hbi : F1 = E.biUnion (fun q => Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ p.1 = q.1 ∧ σ p.2 = q.2) := by
        ext σ; simp only [F1, E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro h; exact ⟨(σ p.1, σ p.2), h, rfl, rfl⟩
        · rintro ⟨q, hq, h1, h2⟩; rwa [h1, h2]
      rw [hbi, Finset.card_biUnion]
      · have hconst : ∀ q ∈ E, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ p.1 = q.1 ∧ σ p.2 = q.2).card = Nat.factorial (n - 2) := by
          intro q hq
          have hqe : q.1.val + 1 = q.2.val := (Finset.mem_filter.mp hq).2
          have hqne : q.1 ≠ q.2 := fun e => by have := congrArg Fin.val e; omega
          exact card_pair_map p.1 p.2 q.1 q.2 hpne hqne
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, edges_card]
      · intro q1 _ q2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h1 h2
        obtain ⟨a1, b1⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨a2, b2⟩ := (Finset.mem_filter.mp h2).2
        exact hne (Prod.ext (a1.symm.trans a2) (b1.symm.trans b2))
    have hF2 : F2.card = (n - 1) * Nat.factorial (n - 2) := by
      have hbi : F2 = E.biUnion (fun q => Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ p.2 = q.1 ∧ σ p.1 = q.2) := by
        ext σ; simp only [F2, E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro h; exact ⟨(σ p.2, σ p.1), h, rfl, rfl⟩
        · rintro ⟨q, hq, h1, h2⟩; rwa [h1, h2]
      rw [hbi, Finset.card_biUnion]
      · have hconst : ∀ q ∈ E, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ p.2 = q.1 ∧ σ p.1 = q.2).card = Nat.factorial (n - 2) := by
          intro q hq
          have hqe : q.1.val + 1 = q.2.val := (Finset.mem_filter.mp hq).2
          have hqne : q.1 ≠ q.2 := fun e => by have := congrArg Fin.val e; omega
          exact card_pair_map p.2 p.1 q.1 q.2 hpne.symm hqne
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, edges_card]
      · intro q1 _ q2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h1 h2
        obtain ⟨a1, b1⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨a2, b2⟩ := (Finset.mem_filter.mp h2).2
        exact hne (Prod.ext (a1.symm.trans a2) (b1.symm.trans b2))
    rw [hunion, Finset.card_union_of_disjoint hdisj, hF1, hF2]
    have hfac : (n - 1) * Nat.factorial (n - 2) = Nat.factorial (n - 1) := by
      have hn2 : 2 ≤ n := by have := p.2.isLt; omega
      have hsub : n - 1 = (n - 2) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    rw [hfac]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, edges_card]
  ring

end OMA.P_mo_209368

theorem OMA.solution : type_of% @OMA.S_mo_209368.main :=
  OMA.P_mo_209368.proof
