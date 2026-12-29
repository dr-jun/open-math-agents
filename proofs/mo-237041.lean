import OMAStatements.S_mo_237041

namespace OMA.P_mo_237041

private lemma rank_le (n m : ℕ) (t : ℚ) :
    Matrix.rank (fun (i : Fin n) (j : Fin m) => t ^ (i.val + j.val) : Matrix (Fin n) (Fin m) ℚ) ≤ 1 := by
  let M : Matrix (Fin n) (Fin m) ℚ := fun i j => t ^ (i.val + j.val)
  let A : Matrix (Fin n) (Fin 1) ℚ := fun i _ => t ^ i.val
  let B : Matrix (Fin 1) (Fin m) ℚ := fun _ j => t ^ j.val
  have hM : M = A * B := by
    ext i j
    change t ^ (i.val + j.val) = ∑ k : Fin 1, t ^ i.val * t ^ j.val
    simp [pow_add]
  change M.rank ≤ 1
  rw [hM]
  calc (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_width A
    _ = 1 := by simp

end OMA.P_mo_237041

theorem OMA.solution : type_of% @OMA.S_mo_237041.main :=
  OMA.P_mo_237041.rank_le
