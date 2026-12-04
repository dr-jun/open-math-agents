import OMAStatements.S_arxiv_2205_09213

-- Credit: @dr-jun
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_09213.main) := by
  intro h
  have h1mem : (1 : ℝ) ∈ spectrum ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [spectrum.mem_iff, map_one, sub_self]
    intro hu
    have h01 : (0 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := isUnit_zero_iff.mp hu
    have hval := congr_fun (congr_fun h01 0) 0
    simp at hval
  have hspec : IsGreatest ((fun μ => |μ|) '' spectrum ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 := by
    refine ⟨⟨1, h1mem, by norm_num⟩, ?_⟩
    rintro x ⟨μ, hμ, rfl⟩
    by_cases hμ1 : μ = 1
    · simp [hμ1]
    · exfalso
      rw [spectrum.mem_iff] at hμ
      apply hμ
      have hsub : algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) μ - 1 =
          algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) (μ - 1) := by
        rw [map_sub, map_one]
      rw [hsub]
      exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hμ1)).map _
  have hbeta : IsGreatest
      (insert (0 : ℝ) {x | ∃ i j : Fin 1, i ≠ j ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = x}) 0 := by
    refine ⟨Set.mem_insert 0 _, ?_⟩
    rintro x (rfl | ⟨i, j, hij, _⟩)
    · exact le_rfl
    · exact absurd (Subsingleton.elim i j) hij
  have hpd := (h 1 1 1 0 Matrix.isSymm_one hspec zero_lt_one hbeta).2.1
  have hzero : OMA.S_arxiv_2205_09213.Bplus 1 1 0 - (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    simp [OMA.S_arxiv_2205_09213.Bplus]
  rw [hzero] at hpd
  have hpos := hpd.det_pos
  simp at hpos
