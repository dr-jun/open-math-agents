import OMAStatements.S_mo_380192

namespace OMA.P_mo_380192

private lemma exists_int (a : ℤ) (k j : ℕ) (hj : j ≤ k) :
    ∃ z : ℤ, (k.factorial : ℚ) * ((a : ℚ) ^ j / (j.factorial : ℚ)) = z := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hj
  refine ⟨(m : ℤ) * a ^ j, ?_⟩
  have hjne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [hm]
  push_cast
  field_simp [hjne]

end OMA.P_mo_380192

theorem OMA.solution : type_of% @OMA.S_mo_380192.main :=
  OMA.P_mo_380192.exists_int
