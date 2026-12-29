import OMAStatements.S_mo_404528

namespace OMA.P_mo_404528

private lemma proof (n a b : ℕ) (hn : 0 < n) (ha : a < n) (hb : b < n) :
    (((a + b) % n : ℕ) : ℝ) / (n : ℝ) =
      if a + b < n then (a : ℝ) / n + (b : ℝ) / n else (a : ℝ) / n + (b : ℝ) / n - 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]
    push_cast
    field_simp [hn0]
  · have hmod : (a + b) % n = a + b - n := by
      have h1 : (a + b) % n = (a + b - n) % n := by
        have := Nat.add_mod_right (a + b - n) n
        rwa [Nat.sub_add_cancel (by omega)] at this
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, Nat.cast_sub (by omega)]
    push_cast
    field_simp [hn0]

end OMA.P_mo_404528

theorem OMA.solution : type_of% @OMA.S_mo_404528.main :=
  OMA.P_mo_404528.proof
