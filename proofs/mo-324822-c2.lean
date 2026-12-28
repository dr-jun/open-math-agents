import OMAStatements.S_mo_324822_c2

namespace OMA.P_mo_324822_c2

open scoped Classical Matrix

private abbrev K4 : SimpleGraph (Fin 4) := ⊤
private abbrev E : Finset (Sym2 (Fin 4)) := K4.edgeFinset
private abbrev G (F : Finset (Sym2 (Fin 4))) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin 4)))

private lemma card_E : E.card = 6 := by decide

private lemma mem_E_iff (u v : Fin 4) : s(u, v) ∈ E ↔ u ≠ v := by
  simp [E]

private lemma adj_G_iff (F : Finset (Sym2 (Fin 4))) (u v : Fin 4) :
    (G F).Adj u v ↔ s(u, v) ∈ F ∧ u ≠ v := by
  simp [G, SimpleGraph.fromEdgeSet_adj]

private lemma adjMatrix_pow_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ∀ (i : ℕ) (u v : Fin 4),
      (M ^ i) u v =
        ∑ w : Fin (i + 1) → Fin 4,
          if w 0 = u ∧ w (Fin.last i) = v then
            ∏ j : Fin i, M (w j.castSucc) (w j.succ)
          else 0
  | 0, u, v => by
    simp only [pow_zero, Matrix.one_apply, Fin.last_zero]
    by_cases h : u = v
    · subst h
      rw [if_pos rfl, Fintype.sum_eq_single (fun _ => u)]
      · simp
      · intro w hw
        have : w 0 ≠ u := fun h0 => hw (funext fun j => by fin_cases j; exact h0)
        simp [this]
    · rw [if_neg h]
      refine (Finset.sum_eq_zero fun w _ => ?_).symm
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact h (h1.symm.trans h2)
  | i + 1, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [adjMatrix_pow_eq M i u, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    have hL : ∀ y : Fin (i + 1) → Fin 4,
        ∑ x : Fin 4, (if y 0 = u ∧ y (Fin.last i) = x then
          (∏ j : Fin i, M (y j.castSucc) (y j.succ)) * M x v else 0) =
        if y 0 = u then (∏ j : Fin i, M (y j.castSucc) (y j.succ)) * M (y (Fin.last i)) v else 0 := by
      intro y
      rw [Finset.sum_eq_single (y (Fin.last i))]
      · simp
      · intro x _ hx; simp [hx.symm]
      · simp
    simp_rw [hL]
    have hR : ∑ w : Fin (i + 2) → Fin 4,
        (if w 0 = u ∧ w (Fin.last (i + 1)) = v then
          ∏ j : Fin (i + 1), M (w j.castSucc) (w j.succ) else 0) =
        ∑ p : Fin 4 × (Fin (i + 1) → Fin 4),
          if Fin.snoc (α := fun _ => Fin 4) p.2 p.1 0 = u ∧ p.1 = v then
            ∏ j : Fin (i + 1),
              M (Fin.snoc (α := fun _ => Fin 4) p.2 p.1 j.castSucc)
                (Fin.snoc (α := fun _ => Fin 4) p.2 p.1 j.succ)
          else 0 := by
      refine (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (i + 2) => Fin 4)) _ _ ?_).symm
      intro p
      simp [Fin.snocEquiv_apply]
    rw [hR, Fintype.sum_prod_type, Finset.sum_eq_single v]
    · refine Finset.sum_congr rfl fun y _ => ?_
      have h0 : Fin.snoc (α := fun _ => Fin 4) y v 0 = y 0 := by
        rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      rw [h0]
      simp only [and_true, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
        Fin.succ_last, Fin.snoc_last]
      by_cases hy : y 0 = u
      · simp only [hy, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have hs : j.castSucc.succ = j.succ.castSucc := rfl
        rw [hs, Fin.snoc_castSucc]
      · simp [hy]
    · intro x _ hx; simp [hx]
    · simp

private lemma alt_sum_superset_eq_zero {W : Finset (Sym2 (Fin 4))} (hcard : W.card < E.card) :
    ∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card * (if W ⊆ F then 1 else 0) = 0 := by
  have hex : ∃ e ∈ E, e ∉ W := by
    by_contra h
    push Not at h
    exact hcard.not_ge (Finset.card_le_card h)
  rcases hex with ⟨e, heE, heW⟩
  refine Finset.sum_involution (fun F _ => if e ∈ F then F.erase e else insert e F) ?_ ?_ ?_ ?_
  · intro F _
    by_cases heF : e ∈ F
    · simp only [heF, ↓reduceIte]
      have hsub : W ⊆ F.erase e ↔ W ⊆ F :=
        ⟨fun h => h.trans (Finset.erase_subset e F),
         fun h x hx => Finset.mem_erase.mpr ⟨fun hx' => heW (hx' ▸ hx), h hx⟩⟩
      simp only [hsub, Finset.card_erase_of_mem heF]
      have hpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨e, heF⟩
      by_cases hWF : W ⊆ F
      · simp only [hWF, ↓reduceIte, mul_one]
        rw [show F.card = (F.card - 1) + 1 from (Nat.sub_add_cancel hpos).symm,
          Nat.add_sub_cancel, pow_succ]
        ring
      · simp [hWF]
    · simp only [heF, ↓reduceIte]
      have hsub : W ⊆ insert e F ↔ W ⊆ F :=
        ⟨fun h x hx => (Finset.mem_insert.mp (h hx)).resolve_left (fun hx' => heW (hx' ▸ hx)),
         fun h => h.trans (Finset.subset_insert e F)⟩
      simp only [hsub, Finset.card_insert_of_notMem heF, pow_succ]
      by_cases hWF : W ⊆ F <;> simp [hWF]
  · intro F _ _
    by_cases heF : e ∈ F
    · simp [heF]
    · simp [heF]
  · intro F hF
    have hFE : F ⊆ E := Finset.mem_powerset.mp hF
    rw [Finset.mem_powerset]
    by_cases heF : e ∈ F
    · simp only [heF, ↓reduceIte]
      exact (Finset.erase_subset e F).trans hFE
    · simp only [heF, ↓reduceIte]
      exact Finset.insert_subset heE hFE
  · intro F _
    by_cases heF : e ∈ F
    · simp [heF, Finset.insert_erase heF]
    · simp [heF, Finset.erase_insert heF]

private lemma alt_sum_pow_eq_zero {i : ℕ} (hi : i < 6) (u v : Fin 4) :
    ∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card * ((G F).adjMatrix ℝ ^ i) u v = 0 := by
  simp_rw [adjMatrix_pow_eq _ i u v, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro w _
  by_cases hend : w 0 = u ∧ w (Fin.last i) = v
  · simp only [hend, and_self, ↓reduceIte]
    by_cases hne : ∀ j : Fin i, w j.castSucc ≠ w j.succ
    · let W : Finset (Sym2 (Fin 4)) := Finset.univ.image (fun j : Fin i => s(w j.castSucc, w j.succ))
      have hWcard : W.card < E.card := by
        calc W.card ≤ Finset.univ.card := Finset.card_image_le
          _ = i := by simp
          _ < 6 := hi
          _ = E.card := card_E.symm
      have hprod : ∀ F : Finset (Sym2 (Fin 4)),
          ∏ j : Fin i, (G F).adjMatrix ℝ (w j.castSucc) (w j.succ) =
            if W ⊆ F then (1 : ℝ) else 0 := by
        intro F
        by_cases hWF : W ⊆ F
        · rw [if_pos hWF]
          apply Finset.prod_eq_one
          intro j _
          rw [SimpleGraph.adjMatrix_apply, if_pos]
          rw [adj_G_iff]
          exact ⟨hWF (Finset.mem_image_of_mem _ (Finset.mem_univ j)), hne j⟩
        · rw [if_neg hWF]
          simp only [W, Finset.subset_iff, Finset.mem_image, Finset.mem_univ, true_and,
            forall_exists_index, forall_apply_eq_imp_iff, not_forall] at hWF
          rcases hWF with ⟨j, hj⟩
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          rw [SimpleGraph.adjMatrix_apply, if_neg]
          rw [adj_G_iff]
          exact fun h => hj h.1
      simp_rw [hprod]
      exact alt_sum_superset_eq_zero hWcard
    · push Not at hne
      rcases hne with ⟨j, hj⟩
      apply Finset.sum_eq_zero
      intro F _
      have hzero : ∏ k : Fin i, (G F).adjMatrix ℝ (w k.castSucc) (w k.succ) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [SimpleGraph.adjMatrix_apply, hj, if_neg ((G F).loopless.irrefl _)]
      simp only [hzero, mul_zero]
  · simp [hend]

private lemma copyCount_G_eq_zero {F : Finset (Sym2 (Fin 4))} (hF : F ⊆ E) (hne : F ≠ E) :
    (G F).copyCount K4 = 0 := by
  by_contra hpos
  have hcopy : SimpleGraph.IsContained K4 (G F) :=
    SimpleGraph.copyCount_pos.mp (Nat.pos_of_ne_zero hpos)
  rcases hcopy with ⟨c⟩
  have hlt : F.card < E.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hF, hne⟩)
  have hle : E.card ≤ F.card := by
    calc E.card
        = (E.image (Sym2.map c)).card :=
          (Finset.card_image_of_injective _ (Sym2.map.injective c.injective)).symm
      _ ≤ F.card := by
        apply Finset.card_le_card
        intro e he
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        induction e' using Sym2.ind with
        | _ u v =>
          have huv : K4.Adj u v := SimpleGraph.mem_edgeFinset.mp he'
          have hadj : (G F).Adj (c u) (c v) := c.toHom.map_rel huv
          exact ((adj_G_iff F (c u) (c v)).mp hadj).1
  omega

private lemma GE_eq_K4 : G E = K4 := by
  dsimp [G, E]
  rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]

theorem main_disproof : ¬ (∀ k : ℕ, 2 ≤ k → ∀ S : SimpleGraph (Fin k), S.Connected → ∀ d : ℕ,
    ∃ Θ : ℕ → Matrix (Fin d) (Fin d) ℝ,
      ∀ (G : SimpleGraph (Fin d)) [DecidableRel G.Adj],
        (G.copyCount S : ℝ) =
          ∑ i ∈ Finset.Icc 1 k, ∑ u : Fin d, ∑ v : Fin d, Θ i u v * (G.adjMatrix ℝ ^ i) u v) := by
  intro h
  have hconn : K4.Connected := by
    refine ⟨fun u v => ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable huv
  obtain ⟨Θ, hΘ⟩ := h 4 (by norm_num) K4 hconn 4
  have hsum :
      ∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card * ((G F).copyCount K4 : ℝ) =
        ∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card *
          ∑ i ∈ Finset.Icc 1 4, ∑ u : Fin 4, ∑ v : Fin 4,
            Θ i u v * ((G F).adjMatrix ℝ ^ i) u v :=
    Finset.sum_congr rfl fun F _ => by rw [hΘ (G F)]
  have hLHS :
      ∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card * ((G F).copyCount K4 : ℝ) =
        (K4.copyCount K4 : ℝ) := by
    rw [Finset.sum_eq_single E]
    · rw [GE_eq_K4, card_E]; norm_num
    · intro F hF hne
      rw [copyCount_G_eq_zero (Finset.mem_powerset.mp hF) hne]
      simp
    · intro hE; exact (hE (Finset.mem_powerset.mpr Finset.Subset.rfl)).elim
  have hRHS :
      ∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card *
          ∑ i ∈ Finset.Icc 1 4, ∑ u : Fin 4, ∑ v : Fin 4,
            Θ i u v * ((G F).adjMatrix ℝ ^ i) u v = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro v _
    have : ∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card * (Θ i u v * ((G F).adjMatrix ℝ ^ i) u v) =
        Θ i u v * ∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card * ((G F).adjMatrix ℝ ^ i) u v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, alt_sum_pow_eq_zero (by have := (Finset.mem_Icc.mp hi).2; omega) u v, mul_zero]
  rw [hLHS, hRHS] at hsum
  have hpos : 0 < K4.copyCount K4 := SimpleGraph.copyCount_pos.mpr ⟨SimpleGraph.Copy.id K4⟩
  exact hpos.ne' (Nat.cast_eq_zero.mp hsum)

end OMA.P_mo_324822_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324822_c2.main) :=
  OMA.P_mo_324822_c2.main_disproof
