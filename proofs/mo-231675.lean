import OMAStatements.S_mo_231675

namespace OMA.P_mo_231675

private lemma proof (d t : ℕ) (hd : 0 < d) :
    (∀ x : ℕ, ((x : ℝ) / d ≤ t ↔ x ≤ d * t)) ∧
    (Finset.Icc 0 (d * t)).card = d * t + 1 := by
  refine ⟨fun x => ?_, by simp⟩
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hdpos]
  constructor
  · intro h
    have : (x : ℝ) ≤ ((d * t : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : (x : ℝ) ≤ ((d * t : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith

end OMA.P_mo_231675

theorem OMA.solution : type_of% @OMA.S_mo_231675.main :=
  OMA.P_mo_231675.proof
