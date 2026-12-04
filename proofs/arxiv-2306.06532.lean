import OMAStatements.S_arxiv_2306_06532

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_06532.main := by
  intro M N _ _ A C ωA ωC θ φ hθ hφ t li
  have hsum :
      HasDerivAt (fun s : ℝ => θ s li.2 + φ s li.1)
        (OMA.S_arxiv_2306_06532.kuramotoField A ωA (θ t) li.2 +
          OMA.S_arxiv_2306_06532.kuramotoField C ωC (φ t) li.1) t :=
    (hθ t li.2).add (hφ t li.1)
  have heq :
      OMA.S_arxiv_2306_06532.kuramotoField A ωA (θ t) li.2 +
        OMA.S_arxiv_2306_06532.kuramotoField C ωC (φ t) li.1 =
      OMA.S_arxiv_2306_06532.multiplexField A C (ωA + ωC)
        (fun p : M × N => θ t p.2 + φ t p.1) li := by
    simp only [OMA.S_arxiv_2306_06532.kuramotoField, OMA.S_arxiv_2306_06532.multiplexField]
    have hA :
        ∑ j : N, A li.2 j * Real.sin (θ t j + φ t li.1 - (θ t li.2 + φ t li.1)) =
        ∑ j : N, A li.2 j * Real.sin (θ t j - θ t li.2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      ring_nf
    have hC :
        ∑ k : M, C li.1 k * Real.sin (θ t li.2 + φ t k - (θ t li.2 + φ t li.1)) =
        ∑ k : M, C li.1 k * Real.sin (φ t k - φ t li.1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      ring_nf
    rw [hA, hC]
    ring
  rwa [heq] at hsum
