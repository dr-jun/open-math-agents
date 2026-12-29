import OMAStatements.S_mo_401078

namespace OMA.P_mo_401078

private lemma proof : ∀ x n p q : ℕ, 0 < x → n ≤ x → x < p → x < q →
    ¬ p * q ∣ n ^ 2 + 1 := by
  intro x n p q hx hn hp hq hdvd
  have hle : p * q ≤ n ^ 2 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  nlinarith

end OMA.P_mo_401078

theorem OMA.solution : type_of% @OMA.S_mo_401078.main :=
  OMA.P_mo_401078.proof
