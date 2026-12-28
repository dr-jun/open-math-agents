import OMAStatements.S_g_symmetric_binary_perceptron_algorithmic_threshold

theorem OMA.solution : type_of% @OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.main := by
  have hdot_flip : ∀ (g : List Int) (s : List Bool),
      OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.dot g
        (OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.flipAll s) =
      - OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.dot g s := by
    intro g
    induction g with
    | nil => intro s; simp [OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.dot]
    | cons a gs ih =>
      intro s
      cases s with
      | nil => simp [OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.dot, OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.flipAll]
      | cons b ss =>
        simp only [OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.flipAll, List.map_cons,
          OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.dot]
        have hspin : OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.spin (!b) =
            - OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.spin b := by
          cases b <;> rfl
        have hih := ih ss
        unfold OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.flipAll at hih
        rw [hspin, hih, Int.mul_neg]
        omega
  have hdot_le : ∀ (g : List Int) (s : List Bool),
      (OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.dot g s).natAbs ≤
        OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.l1Norm g := by
    intro g
    induction g with
    | nil => intro s; simp [OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.dot, OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.l1Norm]
    | cons a gs ih =>
      intro s
      cases s with
      | nil =>
        simp only [OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.dot,
          OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.l1Norm, Int.natAbs_zero]
        exact Nat.zero_le _
      | cons b ss =>
        simp only [OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.dot,
          OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.l1Norm]
        have htri := Int.natAbs_add_le (a * OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.spin b)
          (OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.dot gs ss)
        have hsp : (a * OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.spin b).natAbs = a.natAbs := by
          cases b <;> simp [OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold.spin]
        rw [hsp] at htri
        exact Nat.le_trans htri (Nat.add_le_add_left (ih ss) a.natAbs)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G κ s hf g hg
    rw [hdot_flip, Int.natAbs_neg]
    exact hf g hg
  · intro G κ₁ κ₂ s hκ hf g hg
    exact Nat.le_trans (hf g hg) hκ
  · intro G₁ G₂ κ s hf g hg
    exact hf g (List.mem_append_left G₂ hg)
  · intro G κ s hnorm g hg
    exact Nat.le_trans (hdot_le g s) (hnorm g hg)
