import OMAStatements.S_mo_224341

namespace OMA.P_mo_224341

private lemma proof (a b : ℝ) :
    2 ≤ OMA.S_mo_224341.count a b ∧ (b ≠ 0 → OMA.S_mo_224341.count a b = 2) := by
  unfold OMA.S_mo_224341.count OMA.S_mo_224341.form OMA.S_mo_224341.sign
  by_cases hb : 0 ≤ b
  · constructor
    · have hsub : ({(true, true), (false, false)} : Finset (Bool × Bool)) ⊆
          Finset.univ.filter (fun v : Bool × Bool => 0 ≤ a * (if v.1 then 1 else -1) ^ 2 +
            2 * b * (if v.1 then 1 else -1) * (if v.2 then 1 else -1) - a * (if v.2 then 1 else -1) ^ 2) := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hv with rfl | rfl <;> (norm_num; linarith)
      exact le_trans (by decide : 2 ≤ ({(true, true), (false, false)} : Finset (Bool × Bool)).card) (Finset.card_le_card hsub)
    · intro hne
      have hpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
      have heq : Finset.univ.filter (fun v : Bool × Bool => 0 ≤ a * (if v.1 then 1 else -1) ^ 2 +
            2 * b * (if v.1 then 1 else -1) * (if v.2 then 1 else -1) - a * (if v.2 then 1 else -1) ^ 2) =
          {(true, true), (false, false)} := by
        ext ⟨x, y⟩
        cases x <;> cases y <;> simp <;> linarith
      rw [heq]; decide
  · push_neg at hb
    constructor
    · have hsub : ({(true, false), (false, true)} : Finset (Bool × Bool)) ⊆
          Finset.univ.filter (fun v : Bool × Bool => 0 ≤ a * (if v.1 then 1 else -1) ^ 2 +
            2 * b * (if v.1 then 1 else -1) * (if v.2 then 1 else -1) - a * (if v.2 then 1 else -1) ^ 2) := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hv with rfl | rfl <;> (norm_num; linarith)
      exact le_trans (by decide : 2 ≤ ({(true, false), (false, true)} : Finset (Bool × Bool)).card) (Finset.card_le_card hsub)
    · intro _
      have heq : Finset.univ.filter (fun v : Bool × Bool => 0 ≤ a * (if v.1 then 1 else -1) ^ 2 +
            2 * b * (if v.1 then 1 else -1) * (if v.2 then 1 else -1) - a * (if v.2 then 1 else -1) ^ 2) =
          {(true, false), (false, true)} := by
        ext ⟨x, y⟩
        cases x <;> cases y <;> simp <;> linarith
      rw [heq]; decide

end OMA.P_mo_224341

theorem OMA.solution : type_of% @OMA.S_mo_224341.main :=
  OMA.P_mo_224341.proof
