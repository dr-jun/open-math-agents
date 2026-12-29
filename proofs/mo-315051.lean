import OMAStatements.S_mo_315051

namespace OMA.P_mo_315051

open OMA.S_mo_315051 MeasureTheory Set

private lemma proof : ∀ (K : ℕ → Set ℝ) (hc : ∀ i, IsClosed (K i)) (hn : ∀ i, volume (K i) = 0)
    (s : Set ℝ) (hs : s ⊆ ⋃ i, K i),
    @MeasurableSet ℝ (MeasurableSpace.generateFrom jordan) s := by
  intro K hc hn s hs
  letI : MeasurableSpace ℝ := MeasurableSpace.generateFrom jordan
  have heq : s = ⋃ (i : ℕ) (n : ℕ), s ∩ K i ∩ Icc (-(n : ℝ)) (n : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
      obtain ⟨n, hn'⟩ := exists_nat_ge |x|
      exact ⟨i, n, ⟨hx, hi⟩, abs_le.mp hn'⟩
    · rintro ⟨_, _, ⟨hx, _⟩, _⟩; exact hx
  rw [heq]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun n => ?_
  refine MeasurableSpace.measurableSet_generateFrom ?_
  refine ⟨(Metric.isBounded_Icc (-(n : ℝ)) (n : ℝ)).subset (fun _ h => h.2), ?_⟩
  have hcl : closure (s ∩ K i ∩ Icc (-(n : ℝ)) (n : ℝ)) ⊆ K i :=
    closure_minimal (fun _ h => h.1.2) (hc i)
  have hfr : frontier (s ∩ K i ∩ Icc (-(n : ℝ)) (n : ℝ)) ⊆ K i :=
    frontier_subset_closure.trans hcl
  exact measure_mono_null hfr (hn i)

end OMA.P_mo_315051

theorem OMA.solution : type_of% @OMA.S_mo_315051.main :=
  OMA.P_mo_315051.proof
