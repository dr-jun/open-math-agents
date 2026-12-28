import OMAStatements.S_beilinson_rank_two_genus_two_jacobians

-- Problem: Beilinson conjecture for rank-two regulators of genus-2 Jacobians
-- Source: https://lefttosolve.com/p/beilinson-rank-two-genus-two-jacobians
-- Credit: @dr-jun (Hydrogen / Gemini 4 Hydrogen)

open Filter Module Submodule
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_beilinson_rank_two_genus_two_jacobians.main := by
  intro L hord
  have hord' : analyticOrderAt L 1 = (2 : ℕ) := hord
  have hana : AnalyticAt ℂ L 1 := by
    by_contra h
    rw [analyticOrderAt_of_not_analyticAt h] at hord'
    exact absurd hord' (by decide)
  obtain ⟨g, hg_ana, hg_ne, hfg⟩ := hana.analyticOrderAt_eq_natCast.mp hord'
  refine ⟨g 1, ?_, hg_ne, ?_⟩
  · have hlim : Tendsto g (𝓝[≠] (1 : ℂ)) (𝓝 (g 1)) :=
      hg_ana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with s hs hne
    have hsub : (s - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    have hsm : L s = (s - 1) ^ 2 * g s := by simpa [smul_eq_mul] using hs
    rw [hsm, mul_div_cancel_left₀ _ (pow_ne_zero 2 hsub)]
  · intro H _ _ D _ _ _ _ hD r θ hθ S hS
    have : FiniteDimensional ℝ D := Module.finite_of_finrank_pos (by omega : 0 < finrank ℝ D)
    set P : (Fin 3 → H × ℚ) → ℂ := fun v => (θ (r ∘ v) : ℂ)
    set W : Submodule ℝ D := span ℝ (Set.range fun x : H => r (x, 0))
    have hc : g 1 ≠ 0 := hg_ne
    have hrat_smul : ∀ (q : ℚ) (x : D), q • x = ((q : ℝ) • x) := fun q x => by
      rw [← algebraMap_smul ℝ q x]; rfl
    have hθ_upd : ∀ (u : Fin 3 → D) (i : Fin 3) (c : Fin 3 → ℝ),
        θ (Function.update u i (∑ j : Fin 3, c j • u j)) = c i * θ u := by
      intro u i c
      rw [AlternatingMap.map_update_sum, Finset.sum_eq_single i]
      · rw [AlternatingMap.map_update_smul, smul_eq_mul, Function.update_eq_self]
      · intro j _ hji
        rw [AlternatingMap.map_update_smul]
        have hdup : Function.update u i (u j) j = Function.update u i (u j) i := by
          simp [hji]
        rw [θ.map_eq_zero_of_eq _ hdup hji, smul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hθ_dep : ∀ (u : Fin 3 → D), ¬ LinearIndependent ℝ u → θ u = 0 := by
      intro u hdep
      rw [Fintype.linearIndependent_iff] at hdep
      push Not at hdep
      obtain ⟨c, hsum, j, hj⟩ := hdep
      have hcj : c j ≠ 0 := hj
      have huj : u j = ∑ k : Fin 3, (if k = j then (0 : ℝ) else -c k / c j) • u k := by
        have h1 : c j • u j = - ∑ k ∈ Finset.univ.erase j, c k • u k := by
          have := Finset.add_sum_erase Finset.univ (fun k => c k • u k) (Finset.mem_univ j)
          rw [hsum] at this
          exact eq_neg_of_add_eq_zero_left this
        have h2 : u j = (c j)⁻¹ • (- ∑ k ∈ Finset.univ.erase j, c k • u k) := by
          have := congrArg (fun x : D => (c j)⁻¹ • x) h1
          simpa [inv_smul_smul₀ hcj] using this
        rw [smul_neg, ← neg_smul] at h2
        rw [h2, Finset.smul_sum]
        have h3 : ∑ k : Fin 3, (if k = j then (0 : ℝ) else -c k / c j) • u k =
            ∑ k ∈ Finset.univ.erase j, (-c k / c j) • u k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          simp only [↓reduceIte, zero_smul, zero_add]
          refine Finset.sum_congr rfl fun k hk => ?_
          simp [Finset.ne_of_mem_erase hk]
        rw [h3]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul]; congr 1; field_simp [hcj]
      have hupd := hθ_upd u j (fun k => if k = j then 0 else -c k / c j)
      rw [← huj, Function.update_eq_self] at hupd
      simpa using hupd
    have hθ_det : ∀ (u : Fin 3 → D) (M : Matrix (Fin 3) (Fin 3) ℝ),
        θ (fun j => ∑ i : Fin 3, M i j • u i) = M.det * θ u := by
      intro u M
      have hstep : ∀ (j : Fin 3) (f : Fin 3 → D),
          θ (Function.update f j (∑ i : Fin 3, M i j • u i)) =
          ∑ i : Fin 3, M i j * θ (Function.update f j (u i)) := by
        intro j f
        rw [AlternatingMap.map_update_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [AlternatingMap.map_update_smul, smul_eq_mul]
      set w0 : D := ∑ i : Fin 3, M i 0 • u i
      set w1 : D := ∑ i : Fin 3, M i 1 • u i
      set w2 : D := ∑ i : Fin 3, M i 2 • u i
      have hf : (fun j : Fin 3 => ∑ i : Fin 3, M i j • u i) =
          Function.update (Function.update (Function.update u 0 w0) 1 w1) 2 w2 := by
        funext j; fin_cases j <;> simp [w0, w1, w2]
      rw [hf, show w2 = ∑ i : Fin 3, M i 2 • u i from rfl, hstep 2, Fin.sum_univ_three]
      have hsw2 : ∀ k : Fin 3,
          Function.update (Function.update (Function.update u 0 w0) 1 w1) 2 (u k) =
          Function.update (Function.update (Function.update u 2 (u k)) 0 w0) 1 w1 :=
        fun k => by funext j; fin_cases j <;> simp
      have hsw1 : ∀ k l : Fin 3,
          Function.update (Function.update (Function.update u 2 (u k)) 0 w0) 1 (u l) =
          Function.update (Function.update (Function.update u 2 (u k)) 1 (u l)) 0 w0 :=
        fun k l => by funext j; fin_cases j <;> simp
      have hexp : ∀ k : Fin 3,
          θ (Function.update (Function.update (Function.update u 0 w0) 1 w1) 2 (u k)) =
          ∑ l : Fin 3, M l 1 * ∑ m : Fin 3, M m 0 *
            θ (Function.update (Function.update (Function.update u 2 (u k)) 1 (u l)) 0 (u m)) := by
        intro k
        rw [hsw2 k, show w1 = ∑ i : Fin 3, M i 1 • u i from rfl, hstep 1]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        rw [hsw1 k l, show w0 = ∑ i : Fin 3, M i 0 • u i from rfl, hstep 0]
      simp_rw [hexp, Fin.sum_univ_three]
      have hzero : ∀ (i0 i1 i2 : Fin 3), (i0 = i1 ∨ i0 = i2 ∨ i1 = i2) →
          θ (Function.update (Function.update (Function.update u 2 (u i2)) 1 (u i1)) 0 (u i0)) = 0 := by
        intro i0 i1 i2 hdup
        rcases hdup with rfl | rfl | rfl
        · exact θ.map_eq_zero_of_eq _ (by simp) (by decide : (0 : Fin 3) ≠ 1)
        · exact θ.map_eq_zero_of_eq _ (by simp) (by decide : (0 : Fin 3) ≠ 2)
        · exact θ.map_eq_zero_of_eq _ (by simp) (by decide : (1 : Fin 3) ≠ 2)
      have h012 : θ (Function.update (Function.update (Function.update u 2 (u 2)) 1 (u 1)) 0 (u 0)) = θ u := by
        congr 1; funext j; fin_cases j <;> simp

      have h021 : θ (Function.update (Function.update (Function.update u 2 (u 1)) 1 (u 2)) 0 (u 0)) = - θ u := by
        have : Function.update (Function.update (Function.update u 2 (u 1)) 1 (u 2)) 0 (u 0) =
            u ∘ Equiv.swap 1 2 := by funext j; fin_cases j <;> simp [Equiv.swap_apply_def]
        rw [this]; exact θ.map_swap u (by decide)
      have h102 : θ (Function.update (Function.update (Function.update u 2 (u 2)) 1 (u 0)) 0 (u 1)) = - θ u := by
        have : Function.update (Function.update (Function.update u 2 (u 2)) 1 (u 0)) 0 (u 1) =
            u ∘ Equiv.swap 0 1 := by funext j; fin_cases j <;> simp [Equiv.swap_apply_def]
        rw [this]; exact θ.map_swap u (by decide)
      have h210 : θ (Function.update (Function.update (Function.update u 2 (u 0)) 1 (u 1)) 0 (u 2)) = - θ u := by
        have : Function.update (Function.update (Function.update u 2 (u 0)) 1 (u 1)) 0 (u 2) =
            u ∘ Equiv.swap 0 2 := by funext j; fin_cases j <;> simp [Equiv.swap_apply_def]
        rw [this]; exact θ.map_swap u (by decide)
      have h120 : θ (Function.update (Function.update (Function.update u 2 (u 0)) 1 (u 2)) 0 (u 1)) = θ u := by
        have : Function.update (Function.update (Function.update u 2 (u 0)) 1 (u 2)) 0 (u 1) =
            (u ∘ Equiv.swap 0 2) ∘ Equiv.swap 0 1 := by
          funext j; fin_cases j <;> simp [Equiv.swap_apply_def]
        rw [this, θ.map_swap _ (by decide), θ.map_swap u (by decide), neg_neg]
      have h201 : θ (Function.update (Function.update (Function.update u 2 (u 1)) 1 (u 0)) 0 (u 2)) = θ u := by
        have : Function.update (Function.update (Function.update u 2 (u 1)) 1 (u 0)) 0 (u 2) =
            (u ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 2 := by
          funext j; fin_cases j <;> simp [Equiv.swap_apply_def]
        rw [this, θ.map_swap _ (by decide), θ.map_swap u (by decide), neg_neg]
      have hz01 : ∀ a b : Fin 3,
          θ (Function.update (Function.update (Function.update u 2 (u b)) 1 (u a)) 0 (u a)) = 0 :=
        fun a b => hzero a a b (Or.inl rfl)
      have hz02 : ∀ a b : Fin 3,
          θ (Function.update (Function.update (Function.update u 2 (u a)) 1 (u b)) 0 (u a)) = 0 :=
        fun a b => hzero a b a (Or.inr (Or.inl rfl))
      have hz12 : ∀ a b : Fin 3,
          θ (Function.update (Function.update (Function.update u 2 (u a)) 1 (u a)) 0 (u b)) = 0 :=
        fun a b => hzero b a a (Or.inr (Or.inr rfl))
      simp only [hz01, hz02, hz12, h012, h021, h102, h210, h120, h201, Matrix.det_fin_three]
      ring
    constructor
    · rintro ⟨hr_inj, v, ⟨q, hq, hPv⟩, hrep⟩
      have hθv_ne : θ (r ∘ v) ≠ 0 := by
        intro hz
        apply mul_ne_zero (Rat.cast_ne_zero.mpr hq) hc
        simpa [P, hz] using hPv.symm
      have hli_r : LinearIndependent ℝ (r ∘ v) := by
        by_contra hdep; exact hθv_ne (hθ_dep _ hdep)
      have hspan_r : span ℝ (Set.range (r ∘ v)) = ⊤ := by
        refine eq_top_of_finrank_eq ?_
        rw [finrank_span_eq_card hli_r, Fintype.card_fin, hD]
      let eD : Basis (Fin 3) ℝ D := Basis.mk hli_r (le_of_eq hspan_r.symm)
      have heD_apply : ∀ i : Fin 3, eD i = r (v i) := fun i => Basis.mk_apply hli_r _ i
      have hS_sub : S ⊆ span ℚ (Set.range v) := by
        intro z hz
        have hrz : r z = ∑ i : Fin 3, eD.repr (r z) i • r (v i) := by
          simpa [heD_apply] using (eD.sum_repr (r z)).symm
        have hcoord : ∀ i : Fin 3, ∃ t : ℚ, eD.repr (r z) i = (t : ℝ) := by
          intro i
          obtain ⟨a, ha⟩ := hrep i z hz
          have hupd : θ (r ∘ Function.update v i z) = eD.repr (r z) i * θ (r ∘ v) := by
            have h1 : (r ∘ Function.update v i z) = Function.update (r ∘ v) i (r z) := by
              funext j; by_cases hj : j = i <;> simp [hj]
            rw [h1]
            conv_lhs => rw [hrz]
            exact hθ_upd (r ∘ v) i (fun j => eD.repr (r z) j)
          have hEq : ((eD.repr (r z) i : ℂ)) * ((q : ℂ) * g 1) = (a : ℂ) * g 1 := by
            have h2 : (θ (r ∘ Function.update v i z) : ℂ) = (a : ℂ) * g 1 := ha
            rw [hupd, Complex.ofReal_mul] at h2
            rwa [show ((θ (r ∘ v) : ℝ) : ℂ) = (q : ℂ) * g 1 from hPv] at h2
          have hEq2 : ((eD.repr (r z) i : ℂ)) * (q : ℂ) = (a : ℂ) :=
            mul_right_cancel₀ hc (by simpa [mul_assoc] using hEq)
          have hEqR : eD.repr (r z) i * (q : ℝ) = (a : ℝ) := by exact_mod_cast hEq2
          refine ⟨a / q, ?_⟩
          have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
          push_cast
          exact (eq_div_iff hqR).mpr hEqR
        choose t ht using hcoord
        have hrz_eq : r z = r (∑ i : Fin 3, t i • v i) := by
          rw [hrz, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, ht i, hrat_smul]
        rw [hr_inj hrz_eq]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
      have hspan_v : span ℚ (Set.range v) = ⊤ :=
        top_unique (hS ▸ Submodule.span_le.mpr hS_sub)
      have hli_v : LinearIndependent ℚ v := by
        refine LinearIndependent.of_comp r ?_
        rw [Fintype.linearIndependent_iff]
        intro c hc0
        have hcR : ∑ i : Fin 3, (c i : ℝ) • (r ∘ v) i = 0 := by
          rw [← hc0]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (hrat_smul (c i) (r (v i))).symm
        intro i
        have := Fintype.linearIndependent_iff.mp hli_r (fun j => (c j : ℝ)) hcR i
        exact_mod_cast this
      let bv : Basis (Fin 3) ℚ (H × ℚ) := Basis.mk hli_v (le_of_eq hspan_v.symm)
      have hbv_apply : ∀ i : Fin 3, bv i = v i := fun i => Basis.mk_apply hli_v _ i
      have : FiniteDimensional ℚ (H × ℚ) := Module.Finite.of_basis bv
      have : FiniteDimensional ℚ H :=
        FiniteDimensional.of_injective (LinearMap.inl ℚ H ℚ) LinearMap.inl_injective
      have hfr_prod : finrank ℚ (H × ℚ) = 3 := by
        rw [finrank_eq_card_basis bv, Fintype.card_fin]
      have hfr_H : finrank ℚ H = 2 := by
        have := Module.finrank_prod (R := ℚ) (M := H) (M' := ℚ)
        rw [hfr_prod, Module.finrank_self] at this
        omega
      have hspan_top : span ℝ (Set.range r) = ⊤ :=
        top_unique (hspan_r ▸ Submodule.span_mono (Set.range_comp_subset_range v r))
      have hW_le : finrank ℝ W ≤ 2 := by
        classical
        let bH : Basis (Fin 2) ℚ H := finBasisOfFinrankEq ℚ H hfr_H
        have hW_eq : W = span ℝ (Set.range fun i : Fin 2 => r (bH i, 0)) := by
          apply le_antisymm
          · refine Submodule.span_le.mpr ?_
            rintro _ ⟨x, rfl⟩
            have h0 : (x, (0 : ℚ)) = ∑ i : Fin 2, bH.repr x i • (bH i, (0 : ℚ)) := by
              apply Prod.ext
              · simp only [Fin.sum_univ_two, Prod.fst_add, Prod.smul_fst]
                have hsr := (bH.sum_repr x).symm
                rwa [Fin.sum_univ_two] at hsr
              · simp [Fin.sum_univ_two]
            change r (x, 0) ∈ span ℝ (Set.range fun i : Fin 2 => r (bH i, 0))
            rw [h0, map_sum]
            refine Submodule.sum_mem _ fun i _ => ?_
            rw [map_smul, hrat_smul]
            exact Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
          · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨bH i, rfl⟩)
        rw [hW_eq, show Set.range (fun i : Fin 2 => r (bH i, 0)) =
            (Finset.univ.image (fun i : Fin 2 => r (bH i, 0)) : Set D) by simp]
        exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp))
      have hsup_W : W ⊔ span ℝ {r (0, 1)} = ⊤ := by
        apply top_unique
        rw [← hspan_top]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨⟨x, y⟩, rfl⟩
        have hxy : (x, y) = (x, 0) + y • (0, 1) := by ext <;> simp
        rw [hxy, map_add, map_smul, hrat_smul]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (subset_span ⟨x, rfl⟩))
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (subset_span rfl)))
      have hr01_not_mem : r (0, 1) ∉ W := by
        intro hmem
        have htop : W = ⊤ := by
          have hle : span ℝ {r (0, 1)} ≤ W := Submodule.span_le.mpr (by simpa using hmem)
          rw [← hsup_W, sup_of_le_left hle]
        rw [htop, finrank_top, hD] at hW_le
        omega
      have hW_eq2 : finrank ℝ W = 2 := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (span ℝ {r (0, 1)})
        rw [hsup_W, finrank_top, hD] at h1
        have h2 : finrank ℝ (span ℝ {r (0, 1)}) ≤ 1 := (finrank_span_le_card _).trans (by simp)
        omega
      refine ⟨hfr_H, hspan_top, hW_eq2, hr01_not_mem, ?_⟩
      intro b
      set M : Matrix (Fin 3) (Fin 3) ℚ := bv.toMatrix b
      have hdet_ne : M.det ≠ 0 := by
        have hmul : bv.toMatrix b * b.toMatrix bv = 1 := by
          rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]
        intro h0
        have := congrArg Matrix.det hmul
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
        exact zero_ne_one this
      refine ⟨M.det * q, mul_ne_zero hdet_ne hq, ?_⟩
      have hrb : r ∘ b = fun j => ∑ i : Fin 3, (M i j : ℝ) • (r ∘ v) i := by
        funext j
        have h1 : b j = ∑ i : Fin 3, M i j • bv i := by
          simp [M, Basis.toMatrix_apply, bv.sum_repr (b j)]
        change r (b j) = _
        rw [h1, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hrat_smul, hbv_apply]; rfl
      have hdetR : θ (r ∘ b) = (M.det : ℝ) * θ (r ∘ v) := by
        rw [hrb]
        have h := hθ_det (r ∘ v) (M.map (Rat.castHom ℝ))
        have hd : (M.map (Rat.castHom ℝ)).det = (M.det : ℝ) :=
          ((Rat.castHom ℝ).map_det M).symm
        rw [hd] at h
        exact h
      show (θ (r ∘ b) : ℂ) = ((M.det * q : ℚ) : ℂ) * g 1
      rw [hdetR, Complex.ofReal_mul, Complex.ofReal_ratCast,
        show ((θ (r ∘ v) : ℝ) : ℂ) = (q : ℂ) * g 1 from hPv,
        Rat.cast_mul]
      ring
    · rintro ⟨hfr_H, hspan_top, _, _, hPb⟩
      have : FiniteDimensional ℚ H := Module.finite_of_finrank_pos (by omega : 0 < finrank ℚ H)
      have hfr_prod : finrank ℚ (H × ℚ) = 3 := by
        rw [Module.finrank_prod, hfr_H, Module.finrank_self]
      let b : Basis (Fin 3) ℚ (H × ℚ) := finBasisOfFinrankEq ℚ (H × ℚ) hfr_prod
      have hspan_b : span ℝ (Set.range (r ∘ b)) = ⊤ := by
        apply top_unique
        rw [← hspan_top]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨z, rfl⟩
        have hz : z = ∑ i : Fin 3, b.repr z i • b i := (b.sum_repr z).symm
        rw [hz, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul, hrat_smul]
        exact Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
      have hli_rb : LinearIndependent ℝ (r ∘ b) :=
        linearIndependent_of_top_le_span_of_card_eq_finrank hspan_b.symm.le (by simp [hD])
      have hr_inj : Function.Injective r := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        have hz_eq : z = ∑ i : Fin 3, b.repr z i • b i := (b.sum_repr z).symm
        have hsum : ∑ i : Fin 3, ((b.repr z i : ℚ) : ℝ) • (r ∘ b) i = 0 := by
          have hmap : r z = ∑ i : Fin 3, ((b.repr z i : ℚ) : ℝ) • (r ∘ b) i := by
            conv_lhs => rw [hz_eq]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, hrat_smul]; rfl
          rw [← hmap, hz]
        have hcoeff := Fintype.linearIndependent_iff.mp hli_rb _ hsum
        rw [hz_eq]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : b.repr z i = 0 := by exact_mod_cast hcoeff i
        simp [hi]
      refine ⟨hr_inj, b, hPb b, ?_⟩
      intro i z _
      obtain ⟨q, _, hq_eq⟩ := hPb b
      refine ⟨b.repr z i * q, ?_⟩
      have hrz : r z = ∑ j : Fin 3, ((b.repr z j : ℚ) : ℝ) • (r ∘ b) j := by
        have hz_eq : z = ∑ j : Fin 3, b.repr z j • b j := (b.sum_repr z).symm
        conv_lhs => rw [hz_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, hrat_smul]; rfl
      have hupd : θ (r ∘ Function.update b i z) = ((b.repr z i : ℚ) : ℝ) * θ (r ∘ b) := by
        have h1 : (r ∘ Function.update b i z) = Function.update (r ∘ b) i (r z) := by
          funext j; by_cases hj : j = i <;> simp [hj]
        rw [h1, hrz]
        exact hθ_upd (r ∘ b) i (fun j => ((b.repr z j : ℚ) : ℝ))
      show (θ (r ∘ Function.update b i z) : ℂ) = ((b.repr z i * q : ℚ) : ℂ) * g 1
      rw [hupd, Complex.ofReal_mul, show ((θ (r ∘ b) : ℝ) : ℂ) = (q : ℂ) * g 1 from hq_eq]
      push_cast; ring
