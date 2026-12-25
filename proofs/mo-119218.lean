import OMAStatements.S_mo_119218

open OMA.S_mo_119218

theorem OMA.solution : type_of% @OMA.S_mo_119218.main := by
  intro G A _ _ _ c hc hc1 h1c
  have hlc_add : ∀ (F₁ F₂ : G → A) (ξ : G →₀ ℤ),
      Finsupp.linearCombination ℤ (fun k => F₁ k + F₂ k) ξ =
        Finsupp.linearCombination ℤ F₁ ξ + Finsupp.linearCombination ℤ F₂ ξ := by
    intro F₁ F₂ ξ
    induction ξ using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]; abel
    | single k r => simp [smul_add]
  have hlc_sub : ∀ (F₁ F₂ : G → A) (ξ : G →₀ ℤ),
      Finsupp.linearCombination ℤ (fun k => F₁ k - F₂ k) ξ =
        Finsupp.linearCombination ℤ F₁ ξ - Finsupp.linearCombination ℤ F₂ ξ := by
    intro F₁ F₂ ξ
    induction ξ using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]; abel
    | single k r => simp [smul_sub]
  have hlc_smul : ∀ (g : G) (F : G → A) (ξ : G →₀ ℤ),
      g • Finsupp.linearCombination ℤ F ξ = Finsupp.linearCombination ℤ (fun k => g • F k) ξ := by
    intro g F ξ
    induction ξ using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, smul_add, ihx, ihy]
    | single k r => rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_comm]
  have hlc_const : ∀ (a : A) (ξ : G →₀ ℤ),
      Finsupp.linearCombination ℤ (fun _ : G => a) ξ =
        (Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) ξ) • a := by
    intro a ξ
    induction ξ using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, add_smul, ihx, ihy]
    | single k r => rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  have hsum_map : ∀ (g : G) (ξ : G →₀ ℤ),
      Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) (Finsupp.mapDomain (fun h => g * h) ξ) =
        Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) ξ := by
    intro g ξ
    rw [Finsupp.linearCombination_mapDomain]
    rfl
  have haug_map : ∀ (g : G), ∀ ξ ∈ aug G, Finsupp.mapDomain (fun h => g * h) ξ ∈ aug G := by
    intro g ξ hξ
    change Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) (Finsupp.mapDomain (fun h => g * h) ξ) = 0
    rw [hsum_map]
    exact hξ
  have haug_sum : ∀ ξ ∈ aug G, Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) ξ = 0 :=
    fun _ h => h
  have hcoc_eq : ∀ g h k : G, c (g * h) k + c g h = g • c h k + c g (h * k) := fun g h k => by
    have h0 := hc g h k
    have h1 : (g • c h k + c g (h * k)) - (c (g * h) k + c g h) = 0 := by
      rw [← h0]; abel
    exact (sub_eq_zero.mp h1).symm
  refine ⟨haug_map, ?_, ?_, ?_⟩
  · intro p hp
    constructor
    · apply Prod.ext
      · change (1 : G) • p.1 + Finsupp.linearCombination ℤ (c 1) p.2 = p.1
        rw [one_smul, show c 1 = fun _ => 0 from funext h1c, hlc_const, smul_zero, add_zero]
      · change Finsupp.mapDomain (fun h => 1 * h) p.2 = p.2
        simp_rw [one_mul]; exact Finsupp.mapDomain_id
    · intro g h
      apply Prod.ext
      · simp only [act, smul_add, mul_smul, Finsupp.linearCombination_mapDomain]
        rw [add_assoc]
        congr 1
        rw [hlc_smul g (c h) p.2, ← hlc_add]
        have hconst : Finsupp.linearCombination ℤ (fun _ : G => c g h) p.2 = 0 := by
          rw [hlc_const, haug_sum p.2 hp, zero_smul]
        have hfun : (fun k => c (g * h) k + c g h) =
            (fun k => g • c h k + c g (h * k)) := funext (hcoc_eq g h)
        have heq := congrArg (fun F : G → A => Finsupp.linearCombination ℤ F p.2) hfun
        rw [hlc_add, hconst, add_zero] at heq
        exact heq
      · simp only [act]
        rw [← Finsupp.mapDomain_comp]
        congr 1; funext x; exact mul_assoc g h x
  · intro g p q
    apply Prod.ext
    · simp only [act, Prod.fst_add, Prod.snd_add, smul_add, map_add]; abel
    · simp only [act, Prod.snd_add, Finsupp.mapDomain_add]
  · constructor
    · rintro ⟨φ, hφ⟩
      let f : G → A := fun g => -φ (Finsupp.single g 1 - Finsupp.single 1 1)
      refine ⟨f, by simp [f], fun g h => ?_⟩
      have hξ : Finsupp.single h (1 : ℤ) - Finsupp.single 1 1 ∈ aug G := by
        change Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) _ = 0
        simp
      have heq := congrArg Prod.fst (hφ g _ hξ)
      simp only [act, map_sub, Finsupp.linearCombination_single, one_smul, hc1, sub_zero,
        Finsupp.mapDomain_sub, Finsupp.mapDomain_single, mul_one] at heq
      have hfh : g • (φ (Finsupp.single h 1) - φ (Finsupp.single 1 1)) = -(g • f h) := by
        change g • (φ (Finsupp.single h 1) - φ (Finsupp.single 1 1)) =
          -(g • (-φ (Finsupp.single h 1 - Finsupp.single 1 1)))
        rw [smul_neg, neg_neg, map_sub]
      have hfg : φ (Finsupp.single (g * h) 1) - φ (Finsupp.single g 1) = f g - f (g * h) := by
        change _ = -φ (Finsupp.single g 1 - Finsupp.single 1 1) -
          (-φ (Finsupp.single (g * h) 1 - Finsupp.single 1 1))
        simp only [map_sub]; abel
      rw [hfh, hfg] at heq
      have : c g h = g • f h + (f g - f (g * h)) := by
        rw [← heq]; abel
      rw [this]; abel
    · rintro ⟨f, _, hf⟩
      let φ : (G →₀ ℤ) →+ A := (-(Finsupp.linearCombination ℤ f)).toAddMonoidHom
      refine ⟨φ, fun g ξ hξ => ?_⟩
      apply Prod.ext
      · change g • (-Finsupp.linearCombination ℤ f ξ) + Finsupp.linearCombination ℤ (c g) ξ =
          -Finsupp.linearCombination ℤ f (Finsupp.mapDomain (fun h => g * h) ξ)
        rw [Finsupp.linearCombination_mapDomain, smul_neg, hlc_smul g f ξ]
        have hconst : Finsupp.linearCombination ℤ (fun _ : G => f g) ξ = 0 := by
          rw [hlc_const, haug_sum ξ hξ, zero_smul]
        rw [show c g = fun h => (g • f h - f (g * h)) + f g from funext (hf g),
            hlc_add, hlc_sub, hconst, add_zero]
        change -(Finsupp.linearCombination ℤ fun k => g • f k) ξ +
            ((Finsupp.linearCombination ℤ fun k => g • f k) ξ -
              (Finsupp.linearCombination ℤ fun k => f (g * k)) ξ) =
            -(Finsupp.linearCombination ℤ (f ∘ fun h => g * h)) ξ
        change -(Finsupp.linearCombination ℤ fun k => g • f k) ξ +
            ((Finsupp.linearCombination ℤ fun k => g • f k) ξ -
              (Finsupp.linearCombination ℤ fun k => f (g * k)) ξ) =
            -(Finsupp.linearCombination ℤ fun k => f (g * k)) ξ
        abel
      · rfl
