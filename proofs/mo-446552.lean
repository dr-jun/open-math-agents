import OMAStatements.S_mo_446552

namespace OMA.P_mo_446552

private lemma sup_eq (n : ℕ) (x : ℝ) (hn : 1 ≤ n) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    sSup (Set.range (fun y : Set.Icc (0 : ℝ) 1 => (y : ℝ) - n * |x - y|)) = x := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨x, hx⟩, by simp⟩, ?_⟩
  rintro _ ⟨⟨y, _⟩, rfl⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : (y : ℝ) - x ≤ |x - y| := by
    calc (y : ℝ) - x ≤ |y - x| := le_abs_self _
      _ = |x - y| := abs_sub_comm _ _
  have hmul : |x - y| ≤ (n : ℝ) * |x - y| :=
    le_mul_of_one_le_left (abs_nonneg _) hn1
  linarith

end OMA.P_mo_446552

theorem OMA.solution : type_of% @OMA.S_mo_446552.main :=
  OMA.P_mo_446552.sup_eq
