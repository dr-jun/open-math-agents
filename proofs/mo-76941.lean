import OMAStatements.S_mo_76941

namespace OMA.P_mo_76941

private lemma parity_iff (n : ℕ) (hn : 0 < n) :
    ((∀ i : ℕ, i < n → i % 2 ≠ ((i + 1) % n) % 2) ↔ n % 2 = 0) := by
  constructor
  · intro h
    have hlast := h (n - 1) (by omega)
    have hwrap : (n - 1 + 1) % n = 0 := by
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]
    rw [hwrap] at hlast
    omega
  · intro hev i hi
    by_cases hlast : i + 1 = n
    · rw [hlast, Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : i + 1 < n)]
      omega

end OMA.P_mo_76941

theorem OMA.solution : type_of% @OMA.S_mo_76941.main :=
  OMA.P_mo_76941.parity_iff
