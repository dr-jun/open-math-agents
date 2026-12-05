import OMAStatements.S_mo_459055

open OMA.S_mo_459055 Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_459055.main := by
  intro L k hk μ _ _ ref old z
  split_ifs with hz
  · let f : Fin L → Fin k → ℝ[X] := fun i b => C (edit μ (old i) b) * if ref i ≠ b then X else 1
    have hG : ∑ y : Fin L → Fin k, C (editMass μ old y) * X ^ hammingDist ref y =
        distanceLaw L k (hammingDist ref old) μ := by
      rw [sum_congr rfl fun y _ => show _ = ∏ i, f i (y i) by
          rw [prod_mul_distrib, editMass, map_prod, prod_ite]; simp [hammingDist],
        ← Fintype.prod_sum f]
      have h2 : ∀ i, ∑ b : Fin k, f i b = if ref i = old i then C (1 - μ) + C μ * X
          else C (μ / (k - 1 : ℝ)) + C (1 - μ / (k - 1 : ℝ)) * X := fun i => by
        have ht : ∑ b : Fin k, edit μ (old i) b = 1 := by
          rw [← add_sum_erase _ _ (mem_univ (old i)),
            sum_congr rfl (g := fun _ => μ / (k - 1 : ℝ)) fun b hb => by
              simp [edit, (ne_of_mem_erase hb).symm]]
          have hne : (k - 1 : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ k := mod_cast hk; linarith
          simp [edit, Nat.cast_sub (by omega : 1 ≤ k)]; field_simp; ring
        rw [← add_sum_erase _ _ (mem_univ (ref i))] at ht ⊢
        have hr : ∑ b ∈ univ.erase (ref i), edit μ (old i) b = 1 - edit μ (old i) (ref i) := by
          linarith
        dsimp only [f]
        rw [if_neg (not_not.mpr rfl), mul_one,
          sum_congr rfl fun b hb => by rw [if_pos (ne_of_mem_erase hb).symm],
          ← sum_mul, ← map_sum, hr]
        by_cases h : ref i = old i <;> simp [h, edit, eq_comm]
      rw [prod_congr rfl fun i _ => h2 i, prod_ite]
      have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin L))) (fun i => ref i = old i)
      have hc1 : (univ.filter fun i => ref i = old i).card = L - hammingDist ref old := by
        simpa [hammingDist] using Nat.eq_sub_of_add_eq hc
      simp [distanceLaw, hc1, hammingDist]
    rw [← hG, finsetSum_coeff]
    refine sum_congr rfl fun y _ => ?_
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs <;> first | omega | simp
  · exact sum_eq_zero fun y _ => if_neg (by omega)
