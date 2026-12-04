import OMAStatements.S_arxiv_2606_17366

open OMA.S_arxiv_2606_17366

private def unknottedPerm : Polygon where
  toFun := ![(0 : Vertex), 1, 4, 3, 6, 2, 5]
  invFun := ![(0 : Vertex), 1, 5, 3, 2, 6, 4]
  left_inv := by decide
  right_inv := by decide

private def trefoilPerm : Polygon where
  toFun := ![(0 : Vertex), 1, 4, 2, 5, 3, 6]
  invFun := ![(0 : Vertex), 1, 3, 5, 2, 4, 6]
  left_inv := by decide
  right_inv := by decide

private lemma cone_dist_le :
    ∀ u v : Vertex, u ≠ 0 → v ≠ 0 → u ≠ v →
      squaredDistance 0 u ≤ squaredDistance u v := by
  decide

private lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by
  decide +revert

private lemma sum_without_zero (f : Vertex → ZMod 2) :
    (∑ k : Vertex, if k = 0 then (0 : ZMod 2) else f k) = (∑ k : Vertex, f k) - f 0 := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Vertex))
  have h2 := Finset.add_sum_erase Finset.univ
    (fun k : Vertex => if k = 0 then (0 : ZMod 2) else f k) (Finset.mem_univ (0 : Vertex))
  have hcongr : ∑ k ∈ Finset.univ.erase (0 : Vertex),
      (if k = 0 then (0 : ZMod 2) else f k) =
      ∑ k ∈ Finset.univ.erase (0 : Vertex), f k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    simp [hk0]
  rw [← h2, ← h1, hcongr]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_17366.main := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · unfold projectedGeneralPosition
    decide
  · refine ⟨unknottedPerm, trefoilPerm, ?_, by decide, ?_, ?_⟩
    · rw [Set.range_comp, Set.range_comp, unknottedPerm.range_eq_univ, trefoilPerm.range_eq_univ]
    · have hvis : visits trefoilPerm =
          [⟨0, 31, 132, 0, true⟩, ⟨2, 109, 290, 1, false⟩, ⟨2, 65, 95, 2, true⟩,
           ⟨4, 58, 132, 0, false⟩, ⟨4, 215, 290, 1, true⟩, ⟨6, 45, 95, 2, false⟩] := by
        have hd : diagram trefoilPerm =
            [⟨0, 4, 132, 31, 58, 192⟩, ⟨2, 4, 290, 109, 215, -1098⟩, ⟨2, 6, 95, 65, 45, 525⟩] := by
          decide
        rw [visits, hd]
        simp [List.mergeSort]
      unfold regularDiagram
      rw [hvis]
      decide
    · have hvis : visits trefoilPerm =
          [⟨0, 31, 132, 0, true⟩, ⟨2, 109, 290, 1, false⟩, ⟨2, 65, 95, 2, true⟩,
           ⟨4, 58, 132, 0, false⟩, ⟨4, 215, 290, 1, true⟩, ⟨6, 45, 95, 2, false⟩] := by
        have hd : diagram trefoilPerm =
            [⟨0, 4, 132, 31, 58, 192⟩, ⟨2, 4, 290, 109, 215, -1098⟩, ⟨2, 6, 95, 65, 45, 525⟩] := by
          decide
        rw [visits, hd]
        simp [List.mergeSort]
      rw [gaussWord, hvis]
      decide
  · intro s c
    refine ⟨{
      coeff := fun u v => if u = 0 ∨ v = 0 then 0 else c.coeff u v
      symm := fun u v => by
        by_cases hu : u = 0
        · simp [hu]
        · by_cases hv : v = 0
          · simp [hv]
          · simp [hu, hv, c.symm u v]
      diagonal := fun u => by
        by_cases hu : u = 0
        · simp [hu]
        · simp [hu, c.diagonal u]
      apex := fun u => by simp
      supported := fun u v hne => by
        have hu : u ≠ 0 := fun h => by simp [h] at hne
        have hv : v ≠ 0 := fun h => by simp [h] at hne
        have huv : u ≠ v := fun h => by subst h; simp [c.diagonal u] at hne
        have hcne : c.coeff u v ≠ 0 := by simpa [hu, hv] using hne
        have hle : (squaredDistance u v : ℝ) ≤ s := by
          by_contra hlt
          push Not at hlt
          exact hcne (c.supported u v hlt)
        have h0u : (squaredDistance 0 u : ℝ) ≤ (squaredDistance u v : ℝ) := by
          exact_mod_cast cone_dist_le u v hu hv huv
        have h0v : (squaredDistance 0 v : ℝ) ≤ (squaredDistance u v : ℝ) := by
          have hsym : squaredDistance v u = squaredDistance u v := by
            unfold squaredDistance
            ring
          rw [← hsym]
          exact_mod_cast cone_dist_le v u hv hu huv.symm
        exact ⟨hle, le_trans h0u hle, le_trans h0v hle⟩
    }, ?_⟩
    intro u v
    unfold ConeChain.boundary
    by_cases huv : u = v
    · subst huv
      simp [c.diagonal]
    · by_cases hu : u = 0
      · subst hu
        have hv : v ≠ 0 := Ne.symm huv
        simp only [huv, ↓reduceIte, hv, false_or]
        rw [sum_without_zero (c.coeff v), c.closed v, zero_sub, zmod2_neg_eq, c.symm v 0]
      · by_cases hv : v = 0
        · subst hv
          simp only [huv, ↓reduceIte, false_or]
          rw [sum_without_zero (c.coeff u), c.closed u, zero_sub, zmod2_neg_eq]
        · simp [huv, hu, hv]
