import OMAStatements.S_mo_400809

namespace OMA.P_mo_400809

open Set

private lemma mem_frontier_diff (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) (p : ℝ × ℝ)
    (hp_cl : p ∈ Icc t 1 ×ˢ Icc (0 : ℝ) 1)
    (hp_bd : p.1 = t ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) :
    p ∈ frontier (OMA.S_mo_400809.A \ OMA.S_mo_400809.B t) := by
  have hcl : p ∈ closure (OMA.S_mo_400809.A \ OMA.S_mo_400809.B t) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := min (ε / 2) ((1 - t) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    let x' := if p.1 = t then t + δ else p.1
    refine ⟨(x', p.2), ?_, ?_⟩
    · refine ⟨⟨⟨?_, ?_⟩, hp_cl.2⟩, fun hb => ?_⟩
      · dsimp [x']; split_ifs <;> linarith [hp_cl.1.1]
      · dsimp [x']; split_ifs
        · linarith [min_le_right (ε / 2) ((1 - t) / 2)]
        · exact hp_cl.1.2
      · have hle : x' ≤ t := hb.1.2
        dsimp [x'] at hle
        split_ifs at hle with ht
        · linarith
        · exact ht (le_antisymm hle hp_cl.1.1)
    · rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by simpa using hε⟩
      dsimp [x']
      split_ifs with ht
      · rw [ht, Real.dist_eq, show t - (t + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
        linarith [min_le_left (ε / 2) ((1 - t) / 2)]
      · simpa using hε
  have hnint : p ∉ interior (OMA.S_mo_400809.A \ OMA.S_mo_400809.B t) := by
    intro hi
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
    have hhalf : 0 < ε / 2 := by linarith
    rcases hp_bd with hxt | hx1 | hy0 | hy1
    · have hm := hball (show (p.1 - ε / 2, p.2) ∈ Metric.ball p ε by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq, show p.1 - ε / 2 - p.1 = -(ε / 2) by ring, abs_neg, abs_of_pos hhalf]; linarith, by simpa using hε⟩)
      have hb : (p.1 - ε / 2, p.2) ∈ OMA.S_mo_400809.B t :=
        ⟨⟨hm.1.1.1, by linarith⟩, hm.1.2⟩
      exact hm.2 hb
    · have hm := hball (show (p.1 + ε / 2, p.2) ∈ Metric.ball p ε by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq, show p.1 + ε / 2 - p.1 = ε / 2 by ring, abs_of_pos hhalf]; linarith, by simpa using hε⟩)
      have hle : p.1 + ε / 2 ≤ 1 := hm.1.1.2
      linarith
    · have hm := hball (show (p.1, p.2 - ε / 2) ∈ Metric.ball p ε by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa using hε, by rw [Real.dist_eq, show p.2 - ε / 2 - p.2 = -(ε / 2) by ring, abs_neg, abs_of_pos hhalf]; linarith⟩)
      have hge : 0 ≤ p.2 - ε / 2 := hm.1.2.1
      linarith
    · have hm := hball (show (p.1, p.2 + ε / 2) ∈ Metric.ball p ε by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa using hε, by rw [Real.dist_eq, show p.2 + ε / 2 - p.2 = ε / 2 by ring, abs_of_pos hhalf]; linarith⟩)
      have hle : p.2 + ε / 2 ≤ 1 := hm.1.2.2
      linarith
  exact ⟨hcl, hnint⟩

private lemma proof (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    ∃ a b s : ℝ, 0 < s ∧
      (a, b) ∈ frontier (OMA.S_mo_400809.A \ OMA.S_mo_400809.B t) ∧
      (a + s, b) ∈ frontier (OMA.S_mo_400809.A \ OMA.S_mo_400809.B t) ∧
      (a, b + s) ∈ frontier (OMA.S_mo_400809.A \ OMA.S_mo_400809.B t) ∧
      (a + s, b + s) ∈ frontier (OMA.S_mo_400809.A \ OMA.S_mo_400809.B t) ∧
      (a + s, b) ∉ OMA.S_mo_400809.B t := by
  refine ⟨t, 0, 1 - t, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_frontier_diff t h0 h1 (t, 0) ⟨⟨le_rfl, le_of_lt h1⟩, ⟨le_rfl, by norm_num⟩⟩ (Or.inl rfl)
  · exact mem_frontier_diff t h0 h1 (t + (1 - t), 0) ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, by norm_num⟩⟩ (Or.inr (Or.inl (by ring)))
  · exact mem_frontier_diff t h0 h1 (t, 0 + (1 - t)) ⟨⟨le_rfl, le_of_lt h1⟩, ⟨by linarith, by linarith⟩⟩ (Or.inl rfl)
  · exact mem_frontier_diff t h0 h1 (t + (1 - t), 0 + (1 - t)) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ (Or.inr (Or.inl (by ring)))
  · intro hb
    have hle : t + (1 - t) ≤ t := hb.1.2
    linarith

end OMA.P_mo_400809

theorem OMA.solution : type_of% @OMA.S_mo_400809.main :=
  OMA.P_mo_400809.proof
