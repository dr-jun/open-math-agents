import OMAStatements.S_mo_408581

namespace OMA.P_mo_408581

open OMA.S_mo_408581

private lemma det_eq_4 (M : Matrix (Fin 4) (Fin 4) ℚ) :
    M.det = (M 0 0*(M 1 1*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 1*M 3 3-M 2 3*M 3 1)+M 1 3*(M 2 1*M 3 2-M 2 2*M 3 1))-M 0 1*(M 1 0*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 2-M 2 2*M 3 0))+M 0 2*(M 1 0*(M 2 1*M 3 3-M 2 3*M 3 1)-M 1 1*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 1-M 2 1*M 3 0))-M 0 3*(M 1 0*(M 2 1*M 3 2-M 2 2*M 3 1)-M 1 1*(M 2 0*M 3 2-M 2 2*M 3 0)+M 1 2*(M 2 0*M 3 1-M 2 1*M 3 0))) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
  ring

private lemma r_k1 (x : ℕ) : r 1 x = 1 := by
  unfold r
  rw [Finset.Icc_self, Finset.prod_singleton]
  norm_num

private lemma r_k2 (x : ℕ) : r 2 x = (((x : ℚ) + 1) / 1) ^ 1 := by
  unfold r
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.prod_singleton]
  norm_num

private lemma r_k3 (x : ℕ) : r 3 x = (((x : ℚ) + 1) / 1) ^ 1 * (((x : ℚ) + 2) / 2) ^ 1 := by
  unfold r
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 3)]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.prod_singleton]
  norm_num

private lemma r_k4 (x : ℕ) : r 4 x = (((x : ℚ) + 1) / 1) ^ 1 * (((x : ℚ) + 2) / 2) ^ 2 * (((x : ℚ) + 3) / 3) ^ 1 := by
  unfold r
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 4)]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 3)]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.prod_singleton]
  norm_num

private lemma r_k5 (x : ℕ) : r 5 x = (((x : ℚ) + 1) / 1) ^ 1 * (((x : ℚ) + 2) / 2) ^ 2 * (((x : ℚ) + 3) / 3) ^ 2 * (((x : ℚ) + 4) / 4) ^ 1 := by
  unfold r
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 5)]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 4)]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 3)]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.prod_singleton]
  norm_num

private lemma r_k6 (x : ℕ) : r 6 x = (((x : ℚ) + 1) / 1) ^ 1 * (((x : ℚ) + 2) / 2) ^ 2 * (((x : ℚ) + 3) / 3) ^ 3 * (((x : ℚ) + 4) / 4) ^ 2 * (((x : ℚ) + 5) / 5) ^ 1 := by
  unfold r
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 6)]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 5)]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 4)]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 3)]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.prod_singleton]
  norm_num

private lemma r_k7 (x : ℕ) : r 7 x = (((x : ℚ) + 1) / 1) ^ 1 * (((x : ℚ) + 2) / 2) ^ 2 * (((x : ℚ) + 3) / 3) ^ 3 * (((x : ℚ) + 4) / 4) ^ 3 * (((x : ℚ) + 5) / 5) ^ 2 * (((x : ℚ) + 6) / 6) ^ 1 := by
  unfold r
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 7)]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 6)]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 5)]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 4)]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 3)]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.prod_singleton]
  norm_num

private lemma d_k1 (x : ℕ) (hx : x ≤ 8) : r 1 x = D 1 x := by
  interval_cases x <;> (rw [r_k1]; dsimp only [D]; rw [Matrix.det_fin_one]; norm_num [Matrix.of_apply, Nat.choose])

private lemma d_k2 (x : ℕ) (hx : x ≤ 8) : r 2 x = D 2 x := by
  interval_cases x <;> (rw [r_k2]; dsimp only [D]; rw [Matrix.det_fin_one]; norm_num [Matrix.of_apply, Nat.choose])

private lemma d_k3 (x : ℕ) (hx : x ≤ 8) : r 3 x = D 3 x := by
  interval_cases x <;> (rw [r_k3]; dsimp only [D]; rw [Matrix.det_fin_two]; norm_num [Matrix.of_apply, Nat.choose])

private lemma d_k4 (x : ℕ) (hx : x ≤ 8) : r 4 x = D 4 x := by
  interval_cases x <;> (rw [r_k4]; dsimp only [D]; rw [Matrix.det_fin_two]; norm_num [Matrix.of_apply, Nat.choose])

private lemma d_k5 (x : ℕ) (hx : x ≤ 8) : r 5 x = D 5 x := by
  interval_cases x <;> (rw [r_k5]; dsimp only [D]; rw [Matrix.det_fin_three]; norm_num [Matrix.of_apply, Nat.choose])

private lemma d_k6 (x : ℕ) (hx : x ≤ 8) : r 6 x = D 6 x := by
  interval_cases x <;> (rw [r_k6]; dsimp only [D]; rw [Matrix.det_fin_three]; norm_num [Matrix.of_apply, Nat.choose])

private lemma d_k7 (x : ℕ) (hx : x ≤ 8) : r 7 x = D 7 x := by
  interval_cases x <;> (rw [r_k7]; dsimp only [D]; rw [det_eq_4]; norm_num [Matrix.of_apply, Nat.choose])

private lemma proof : ∀ k x : ℕ, 1 ≤ k → k ≤ 7 → x ≤ 8 → r k x = D k x := by
  intro k x hk1 hk2 hx
  interval_cases k
  · exact d_k1 x hx
  · exact d_k2 x hx
  · exact d_k3 x hx
  · exact d_k4 x hx
  · exact d_k5 x hx
  · exact d_k6 x hx
  · exact d_k7 x hx

end OMA.P_mo_408581

theorem OMA.solution : type_of% @OMA.S_mo_408581.main :=
  OMA.P_mo_408581.proof
