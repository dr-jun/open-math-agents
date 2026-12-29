import OMAStatements.S_mo_362173

namespace OMA.P_mo_362173

private lemma entry_eq {R : Type*} [Zero R] [One R] (a b c : R) :
    (OMA.S_mo_362173.U a b c 0 0 = 1) ∧ (OMA.S_mo_362173.U a b c 0 1 = a) ∧
    (OMA.S_mo_362173.U a b c 0 2 = c) ∧ (OMA.S_mo_362173.U a b c 1 0 = 0) ∧
    (OMA.S_mo_362173.U a b c 1 1 = 1) ∧ (OMA.S_mo_362173.U a b c 1 2 = b) ∧
    (OMA.S_mo_362173.U a b c 2 0 = 0) ∧ (OMA.S_mo_362173.U a b c 2 1 = 0) ∧
    (OMA.S_mo_362173.U a b c 2 2 = 1) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma proof (p : ℕ) (a b c x y z : ZMod p) :
    OMA.S_mo_362173.U a b c * OMA.S_mo_362173.U x y z =
      OMA.S_mo_362173.U x y z * OMA.S_mo_362173.U a b c ↔ a * y = x * b := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := entry_eq a b c
  obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22⟩ := entry_eq x y z
  constructor
  · intro h
    have e := congr_fun (congr_fun h 0) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, h00, h01, h02, k02, k12, k22,
      k00, k01, h12, h22] at e
    linear_combination e
  · intro h
    ext i j
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three,
        h00, h01, h02, h10, h11, h12, h20, h21, h22,
        k00, k01, k02, k10, k11, k12, k20, k21, k22] <;>
      first | ring1 | (rw [h]; ring1)

end OMA.P_mo_362173

theorem OMA.solution : type_of% @OMA.S_mo_362173.main :=
  OMA.P_mo_362173.proof
