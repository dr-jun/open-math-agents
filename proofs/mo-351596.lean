import OMAStatements.S_mo_351596

open OMA.S_mo_351596

theorem OMA.solution : type_of% @OMA.S_mo_351596.main := by
  intro G E J _ _ _ π K γ D V hfin hd hinv hirr v l hv hl hn
  dsimp only
  have hvV : v ∈ V := by
    rw [hfin]
    have heq : Submodule.span ℂ (Set.range fun k : K => π k v) = Submodule.span ℂ {v} := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        dsimp only
        rw [hv k.val k.property]
        exact Submodule.subset_span (Set.mem_singleton v)
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        apply Submodule.subset_span
        refine ⟨⟨1, K.one_mem⟩, ?_⟩
        dsimp only
        rw [map_one]
        rfl
    rw [heq]
    exact Module.Finite.span_of_finite ℂ (Set.finite_singleton v)
  have hv_ne : v ≠ 0 := by
    intro h0
    have : l v = 0 := by simp [h0]
    exact one_ne_zero (hn.symm.trans this)
  have h1 : ∀ g k k' : G, k ∈ K → k' ∈ K → coeff π l v (k * g * k') = coeff π l v g := by
    intro g k k' hk hk'
    change l (π (k * g * k') v) = l (π g v)
    rw [map_mul, map_mul]
    change l (π k (π g (π k' v))) = l (π g v)
    rw [hv k' hk', hl k hk]
  have h3 : ∀ x ∈ V,
      (∀ k ∈ K, ∀ g, coeff π l (π k x) g = coeff π l x (g * k)) ∧
      ∀ j g, coeff π l (D j x) g =
        deriv (fun t : ℝ => coeff π l x (g * γ j (.ofAdd t))) 0 := by
    intro x hx
    refine ⟨fun k _ g => ?_, fun j g => ?_⟩
    · change l (π g (π k x)) = l (π (g * k) x)
      rw [map_mul]
      rfl
    · let L : E →L[ℝ] ℂ := (l.comp (π g)).restrictScalars ℝ
      have hhd := hd x hx j
      have hL : HasDerivAt (fun t : ℝ => L (π (γ j (.ofAdd t)) x)) (L (D j x)) 0 := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero] at hhd ⊢
        have hbig : (fun t : ℝ => L (π (γ j (.ofAdd (0 + t))) x) -
              L (π (γ j (.ofAdd 0)) x) - t • L (D j x)) =O[nhds 0]
            (fun t : ℝ => π (γ j (.ofAdd (0 + t))) x -
              π (γ j (.ofAdd 0)) x - t • D j x) := by
          refine Asymptotics.IsBigO.of_bound ‖L‖ ?_
          filter_upwards with t
          have hsub : L (π (γ j (.ofAdd (0 + t))) x) -
              L (π (γ j (.ofAdd 0)) x) - t • L (D j x) =
              L (π (γ j (.ofAdd (0 + t))) x - π (γ j (.ofAdd 0)) x - t • D j x) := by
            rw [map_sub, map_sub, map_smul]
          rw [hsub]
          exact L.le_opNorm _
        exact hbig.trans_isLittleO hhd
      have heq : (fun t : ℝ => L (π (γ j (.ofAdd t)) x)) =
          (fun t : ℝ => coeff π l x (g * γ j (.ofAdd t))) := by
        ext t
        change l (π g (π (γ j (.ofAdd t)) x)) = l (π (g * γ j (.ofAdd t)) x)
        rw [map_mul]
        rfl
      rw [heq] at hL
      exact hL.deriv.symm
  have h2 : Set.InjOn (coeff π l) (V : Set E) := by
    let U : Submodule ℂ E := V ⊓ LinearMap.ker (coeff π l)
    have hUinv : invariant π K D U := by
      refine ⟨fun x hx k hk => ⟨hinv.1 x hx.1 k hk, ?_⟩,
        fun x hx j => ⟨hinv.2 x hx.1 j, ?_⟩⟩
      · change coeff π l (π k x) = 0
        ext g
        rw [(h3 x hx.1).1 k hk g, hx.2]
        rfl
      · change coeff π l (D j x) = 0
        ext g
        rw [(h3 x hx.1).2 j g, hx.2]
        change deriv (fun _ : ℝ => (0 : ℂ)) 0 = 0
        simp
    have hU : U = ⊥ := by
      rcases hirr U inf_le_left hUinv with hbot | htop
      · exact hbot
      · exfalso
        have hvU : v ∈ U := htop.symm ▸ hvV
        have h0 : coeff π l v 1 = 0 := congr_fun hvU.2 1
        change l (π 1 v) = 0 at h0
        rw [map_one] at h0
        change l v = 0 at h0
        rw [hn] at h0
        exact one_ne_zero h0
    intro x hx y hy hxy
    have hsub : x - y ∈ U := ⟨V.sub_mem hx hy, by
      change coeff π l (x - y) = 0
      rw [map_sub, hxy, sub_self]⟩
    rw [hU] at hsub
    exact sub_eq_zero.mp hsub
  have h4 : IsLeast {W : Submodule ℂ (G → ℂ) | coeff π l v ∈ W ∧ stable K γ W}
      (V.map (coeff π l)) := by
    refine ⟨⟨⟨v, hvV, rfl⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ k hk
      refine ⟨π k x, hinv.1 x hx k hk, ?_⟩
      ext g
      exact (h3 x hx).1 k hk g
    · rintro _ ⟨x, hx, rfl⟩ j
      refine ⟨D j x, hinv.2 x hx j, ?_⟩
      ext g
      exact (h3 x hx).2 j g
    · intro W hW
      let U : Submodule ℂ E := V ⊓ W.comap (coeff π l)
      have hUinv : invariant π K D U := by
        refine ⟨fun x hx k hk => ⟨hinv.1 x hx.1 k hk, ?_⟩,
          fun x hx j => ⟨hinv.2 x hx.1 j, ?_⟩⟩
        · change coeff π l (π k x) ∈ W
          have heq : coeff π l (π k x) = fun g => coeff π l x (g * k) := by
            ext g; exact (h3 x hx.1).1 k hk g
          rw [heq]
          exact hW.2.1 _ hx.2 k hk
        · change coeff π l (D j x) ∈ W
          have heq : coeff π l (D j x) =
              fun g => deriv (fun t : ℝ => coeff π l x (g * γ j (.ofAdd t))) 0 := by
            ext g; exact (h3 x hx.1).2 j g
          rw [heq]
          exact hW.2.2 _ hx.2 j
      have hU : U = V := by
        rcases hirr U inf_le_left hUinv with hbot | htop
        · exfalso
          have hvU : v ∈ U := ⟨hvV, hW.1⟩
          rw [hbot] at hvU
          exact hv_ne hvU
        · exact htop
      rintro _ ⟨x, hx, rfl⟩
      have hxU : x ∈ U := hU.symm ▸ hx
      exact hxU.2
  exact ⟨h1, h2, h3, h4⟩
