import OMAStatements.S_mo_135387

namespace OMA.P_mo_135387

private def Mnat : Matrix (Fin 2) (Fin 2) ℕ := !![5, 2; 2, 1]

private lemma Mnat_pow_bounds : ∀ k : ℕ, 0 < k →
    5 ≤ (Mnat ^ k) 0 0 ∧ 1 ≤ (Mnat ^ k) 1 1 := by
  have m00 : Mnat 0 0 = 5 := rfl
  have m01 : Mnat 0 1 = 2 := rfl
  have m10 : Mnat 1 0 = 2 := rfl
  have m11 : Mnat 1 1 = 1 := rfl
  intro k hk
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [pow_one]; exact ⟨le_of_eq m00.symm, le_of_eq m11.symm⟩
    | succ m =>
      obtain ⟨h0, h1⟩ := ih (by omega)
      rw [pow_succ]
      constructor
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, m00, m10]
        omega
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, m01, m11]
        omega

private lemma proof :
    ∀ U V : Matrix (Fin 2) (Fin 2) ℂ, U = !![1, 2; 0, 1] → V = !![1, 0; 2, 1] →
      U * V = !![5, 2; 2, 1] ∧ ∀ k : ℕ, 0 < k → ¬ IsNilpotent ((U * V) ^ k - 1) := by
  intro U V hU hV
  have hUV : U * V = !![5, 2; 2, 1] := by
    subst hU hV
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hUV, fun k hk hnil => ?_⟩
  rw [hUV] at hnil
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![5, 2; 2, 1]
  have hMcast : M = Mnat.map (Nat.castRingHom ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mnat]
  have hpow_cast : M ^ k = (Mnat ^ k).map (Nat.castRingHom ℂ) := by
    rw [hMcast, ← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
  have hdetM : M.det = 1 := by
    rw [Matrix.det_fin_two]; simp [M]; norm_num
  have hdetMk : (M ^ k).det = 1 := by
    rw [Matrix.det_pow, hdetM, one_pow]
  set a := (M ^ k) 0 0
  set b := (M ^ k) 0 1
  set c := (M ^ k) 1 0
  set d := (M ^ k) 1 1
  have hadbc : a * d - b * c = 1 := (Matrix.det_fin_two (M ^ k)).symm.trans hdetMk
  have hdet_sub : (M ^ k - 1).det = 2 - (a + d) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, sub_zero]
    linear_combination hadbc
  obtain ⟨ha5, hd1⟩ := Mnat_pow_bounds k hk
  have ha_eq : a = ((Mnat ^ k) 0 0 : ℂ) := by simp [a, hpow_cast]
  have hd_eq : d = ((Mnat ^ k) 1 1 : ℂ) := by simp [d, hpow_cast]
  have hne : (M ^ k - 1).det ≠ 0 := by
    rw [hdet_sub, ha_eq, hd_eq]
    intro h0
    have hnat : ((Mnat ^ k) 0 0 + (Mnat ^ k) 1 1 : ℕ) = 2 := by
      have : ((Mnat ^ k) 0 0 + (Mnat ^ k) 1 1 : ℂ) = 2 := by linear_combination -h0
      exact_mod_cast this
    omega
  obtain ⟨m, hm⟩ := hnil
  have hdet0 : (0 : Matrix (Fin 2) (Fin 2) ℂ).det = 0 := by simp [Matrix.det_fin_two]
  have hpow0 : ((M ^ k - 1).det) ^ m = 0 := by
    rw [← Matrix.det_pow, show (M ^ k - 1) ^ m = 0 from hm, hdet0]
  exact hne (eq_zero_of_pow_eq_zero hpow0)

end OMA.P_mo_135387

theorem OMA.solution : type_of% @OMA.S_mo_135387.main :=
  OMA.P_mo_135387.proof
