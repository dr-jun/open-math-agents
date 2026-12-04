import OMAStatements.S_arxiv_1911_03687

open Filter Topology

private def zeroFieldNet : OMA.S_arxiv_1911_03687.Network 1 2 where
  input := fun _ _ => 1
  output := fun i _ => if i = 0 then 2 else 0
  rate := fun _ => 1
  rate_pos := fun _ => by norm_num
  changes := fun i => by
    fin_cases i
    · intro h
      have h0 := congr_fun h 0
      simp at h0
    · intro h
      have h0 := congr_fun h 0
      simp at h0

private lemma zeroFieldNet_change_zero :
    OMA.S_arxiv_1911_03687.change zeroFieldNet 0 = fun _ => (1 : ℝ) := by
  funext j
  fin_cases j
  simp [OMA.S_arxiv_1911_03687.change, zeroFieldNet]
  norm_num

private lemma zeroFieldNet_field_eq_zero (x : OMA.S_arxiv_1911_03687.State 1) :
    OMA.S_arxiv_1911_03687.field zeroFieldNet x = 0 := by
  funext j
  fin_cases j
  simp [OMA.S_arxiv_1911_03687.field, OMA.S_arxiv_1911_03687.flux,
    OMA.S_arxiv_1911_03687.change, zeroFieldNet, Fin.sum_univ_two]
  ring

private lemma zeroFieldNet_mem_stoich (v : OMA.S_arxiv_1911_03687.State 1) :
    v ∈ OMA.S_arxiv_1911_03687.stoich zeroFieldNet := by
  have h0 : OMA.S_arxiv_1911_03687.change zeroFieldNet 0 ∈
      OMA.S_arxiv_1911_03687.stoich zeroFieldNet :=
    Submodule.subset_span ⟨0, rfl⟩
  have hsmul := Submodule.smul_mem (OMA.S_arxiv_1911_03687.stoich zeroFieldNet) (v 0) h0
  convert hsmul using 1
  funext j
  fin_cases j
  simp [zeroFieldNet_change_zero]

private lemma zeroFieldNet_isStable (a : OMA.S_arxiv_1911_03687.State 1) :
    OMA.S_arxiv_1911_03687.IsStable zeroFieldNet a := by
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro T hT u hu _ h0norm t ht
  have hconst : u t = u 0 := by
    by_cases hT0 : T = 0
    · subst hT0
      have ht0 : t = 0 := by
        rcases ht with ⟨h1, h2⟩
        linarith
      simp [ht0]
    · have hpos : (0 : ℝ) < T := lt_of_le_of_ne hT (Ne.symm hT0)
      have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt u 0 (Set.Icc 0 T) s := by
        intro s hs
        have h := (hu s hs).2
        rw [zeroFieldNet_field_eq_zero] at h
        exact h
      have hdiff : DifferentiableOn ℝ u (Set.Icc (0 : ℝ) T) := fun s hs =>
        (hderiv s hs).differentiableWithinAt
      have hfdz : ∀ s ∈ Set.Icc (0 : ℝ) T, fderivWithin ℝ u (Set.Icc (0 : ℝ) T) s = 0 := by
        intro s hs
        have hf := (hderiv s hs).hasFDerivWithinAt
        rw [hf.fderivWithin (uniqueDiffOn_Icc hpos s hs)]
        simp
      exact (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero hdiff hfdz ht ⟨le_rfl, hT⟩
  rw [hconst]
  exact h0norm

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_03687.main) := by
  intro hmain
  let a : OMA.S_arxiv_1911_03687.State 1 := fun _ => 1
  have ha_pos : a ∈ OMA.S_arxiv_1911_03687.positive 1 := by
    intro j
    fin_cases j
    norm_num [a]
  have ha_eq : OMA.S_arxiv_1911_03687.field zeroFieldNet a = 0 :=
    zeroFieldNet_field_eq_zero a
  have ha_stab : OMA.S_arxiv_1911_03687.IsStable zeroFieldNet a :=
    zeroFieldNet_isStable a
  rcases hmain 1 2 (by norm_num) (by norm_num) zeroFieldNet a ha_pos ha_eq ha_stab with
    ⟨_, _, _, _, _, hAtt⟩
  rcases hAtt with ⟨δ, hδpos, hAtt⟩
  let x : OMA.S_arxiv_1911_03687.State 1 := fun _ => 1 + δ / 2
  have hx_class : x ∈ OMA.S_arxiv_1911_03687.positiveClass zeroFieldNet a := by
    refine ⟨?_, zeroFieldNet_mem_stoich (x - a)⟩
    intro j
    fin_cases j
    dsimp [x]
    linarith
  have hx_norm : ‖x - a‖ < δ := by
    rw [pi_norm_lt_iff hδpos]
    intro j
    fin_cases j
    dsimp [x, a]
    rw [show (1 + δ / 2 - 1 : ℝ) = δ / 2 by ring, abs_of_pos (by linarith)]
    linarith
  have hconst_sol : OMA.S_arxiv_1911_03687.IsForwardSolution zeroFieldNet x (fun _ => x) := by
    refine ⟨rfl, fun t _ => ⟨hx_class.1, ?_⟩⟩
    rw [zeroFieldNet_field_eq_zero]
    exact hasDerivWithinAt_const t (Set.Ici 0) x
  have htend : Tendsto (fun _ : ℝ => x) atTop (𝓝 a) :=
    (hAtt x hx_class hx_norm).2 (fun _ => x) hconst_sol
  have hxa : x = a := tendsto_nhds_unique tendsto_const_nhds htend
  have h0 : x 0 = a 0 := congr_fun hxa 0
  dsimp [x, a] at h0
  linarith
