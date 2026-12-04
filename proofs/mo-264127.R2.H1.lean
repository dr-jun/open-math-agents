import OMAReductions.R_mo_264127_R2

-- Step mo-264127.R2.H1: hypothesis H1 of reduction mo-264127.R2
-- Credit: @dr-jun

namespace OMA.MO264127R2H1

open OMA.S_mo_264127

private lemma exists_equiv_extend {α : Type} [Fintype α] [DecidableEq α]
    (A : Finset α) (f : α → α) (hf : Set.InjOn f (A : Set α)) :
    ∃ σ : α ≃ α, ∀ a ∈ A, σ a = f a := by
  classical
  let B : Finset α := A.image f
  have hcard : A.card = B.card := (Finset.card_image_of_injOn hf).symm
  have hcard_compl : Fintype.card {a : α // a ∉ A} = Fintype.card {b : α // b ∉ B} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp only [Fintype.card_coe, hcard]
  let e_in : {a : α // a ∈ A} ≃ {b : α // b ∈ B} :=
    Equiv.ofBijective
      (fun a => ⟨f a.1, Finset.mem_image_of_mem f a.2⟩)
      ⟨fun a₁ a₂ h => Subtype.ext (hf a₁.2 a₂.2 (congrArg Subtype.val h)),
       fun b => by
         rcases Finset.mem_image.mp b.2 with ⟨a, ha, hfa⟩
         exact ⟨⟨a, ha⟩, Subtype.ext hfa⟩⟩
  let e_out : {a : α // a ∉ A} ≃ {b : α // b ∉ B} := Fintype.equivOfCardEq hcard_compl
  let σ : α ≃ α :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr e_in e_out).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨σ, fun a ha => ?_⟩
  simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos ha, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.sumCompl_apply_inl]
  rfl

private lemma hit_map {V : Type} {R T : V → V → Prop} {q : V → V}
    (hmap : ∀ a b, R a b → q a ≠ q b → T (q a) (q b))
    (σ : V × V ≃ V × V)
    (hσ : ∀ e : V × V, R e.1 e.2 → q e.1 ≠ q e.2 → σ e = (q e.1, q e.2))
    {k : ℕ} {x y : V} {w : Fin k → V × V}
    (h : hit R x y k w) :
    hit T (q x) (q y) k (fun i => σ (w i)) := by
  induction k generalizing x with
  | zero =>
    change x = y at h
    change q x = q y
    exact congrArg q h
  | succ k ih =>
    rcases h with htail | ⟨hx, hR, htail⟩
    · exact Or.inl (ih htail)
    · by_cases hq : q (w 0).1 = q (w 0).2
      · have hqx : q x = q (w 0).2 := by rw [hx, hq]
        rw [hqx]
        exact Or.inl (ih htail)
      · have hσ0 : σ (w 0) = (q (w 0).1, q (w 0).2) := hσ (w 0) hR hq
        refine Or.inr ⟨?_, ?_, ?_⟩
        · dsimp only; rw [hσ0, hx]
        · dsimp only; rw [hσ0]
          exact hmap (w 0).1 (w 0).2 hR hq
        · dsimp only; rw [hσ0]
          exact ih htail

private lemma successes_le_of_equiv {V : Type} [Fintype V] {R T : V → V → Prop} {q : V → V}
    (hmap : ∀ a b, R a b → q a ≠ q b → T (q a) (q b))
    (σ : V × V ≃ V × V)
    (hσ : ∀ e : V × V, R e.1 e.2 → q e.1 ≠ q e.2 → σ e = (q e.1, q e.2))
    (x y : V) (k : ℕ) :
    successes R x y k ≤ successes T (q x) (q y) k := by
  classical
  unfold successes
  refine Finset.card_le_card_of_injOn (fun w i => σ (w i)) ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hit_map hmap σ hσ hw
  · intro w₁ _ w₂ _ h
    funext i
    exact σ.injective (congrFun h i)

private lemma successes_bound {V : Type} [Fintype V] (R : V → V → Prop) (x y : V) (k : ℕ) :
    successes R x y k ≤ ((Fintype.card V) ^ 2) ^ k := by
  classical
  unfold successes
  simpa [Fintype.card_fun, Fintype.card_prod, pow_two] using
    (Finset.card_filter_le (s := Finset.univ) (p := fun w => hit R x y k w))

private lemma summable_coeff {V : Type} [Fintype V] (R : V → V → Prop) (x y : V)
    (t : ℝ) (ht : 0 ≤ t) :
    Summable (fun k : ℕ => (successes R x y k : ℝ) * t ^ k / (k.factorial : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (Real.summable_pow_div_factorial ((Fintype.card V : ℝ) ^ 2 * t))
  rw [mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast successes_bound R x y k

end OMA.MO264127R2H1

theorem OMA.solution : OMA.R_mo_264127_R2.H1 := by
  intro V _ R T q hmap hinj x y t ht
  classical
  let A : Finset (V × V) := Finset.univ.filter fun e => R e.1 e.2 ∧ q e.1 ≠ q e.2
  have hf : Set.InjOn (fun e : V × V => (q e.1, q e.2)) (A : Set (V × V)) := by
    intro e₁ he₁ e₂ he₂ heq
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    have h1 : q e₁.1 = q e₂.1 := congrArg Prod.fst heq
    have h2 : q e₁.2 = q e₂.2 := congrArg Prod.snd heq
    obtain ⟨ha, hb⟩ := hinj e₁.1 e₁.2 e₂.1 e₂.2 he₁.1 he₂.1 he₁.2 h1 h2
    exact Prod.ext ha hb
  obtain ⟨σ, hσA⟩ := OMA.MO264127R2H1.exists_equiv_extend A (fun e => (q e.1, q e.2)) hf
  have hσ : ∀ e : V × V, R e.1 e.2 → q e.1 ≠ q e.2 → σ e = (q e.1, q e.2) := by
    intro e hR hne
    exact hσA e (by simp [A, hR, hne])
  unfold OMA.S_mo_264127.prob
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (OMA.MO264127R2H1.summable_coeff R x y t ht).tsum_le_tsum
    (fun k => ?_) (OMA.MO264127R2H1.summable_coeff T (q x) (q y) t ht)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast OMA.MO264127R2H1.successes_le_of_equiv hmap σ hσ x y k
