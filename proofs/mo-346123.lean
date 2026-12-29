import OMAStatements.S_mo_346123

namespace OMA.P_mo_346123

private lemma proof : ∀ (p : ℕ), p.Prime → ∀ x : ℤ,
    ∃ U V : Matrix (Fin 2) (Fin 2) ℤ, IsUnit U.det ∧ IsUnit V.det ∧
      U * !![(p : ℤ), 0; x, (p : ℤ)] * V =
        Matrix.diagonal ![(Int.gcd x p : ℤ), ((p : ℤ) ^ 2) / (Int.gcd x p : ℤ)] := by
  intro p hp x
  by_cases hdv : (p : ℤ) ∣ x
  · obtain ⟨k, rfl⟩ := hdv
    have hgcd : Int.gcd ((p : ℤ) * k) (p : ℤ) = p := by
      have hd : p ∣ Int.gcd ((p : ℤ) * k) (p : ℤ) :=
        Int.dvd_gcd (dvd_mul_right (p : ℤ) k) dvd_rfl
      have hd2 : Int.gcd ((p : ℤ) * k) (p : ℤ) ∣ p := by
        exact_mod_cast Int.gcd_dvd_right ((p : ℤ) * k) (p : ℤ)
      exact Nat.dvd_antisymm hd2 hd
    refine ⟨!![1, 0; -k, 1], 1, ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · simp
    · rw [hgcd]
      have hdiv : ((p : ℤ) ^ 2) / (p : ℤ) = (p : ℤ) := by
        have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        rw [sq, Int.mul_ediv_cancel _ hpne]
      rw [hdiv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  · have hgcd : Int.gcd x (p : ℤ) = 1 := by
      have hd : Int.gcd x (p : ℤ) ∣ p := by
        exact_mod_cast Int.gcd_dvd_right x (p : ℤ)
      rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h2
      · exact h1
      · exfalso
        apply hdv
        have : (Int.gcd x (p : ℤ) : ℤ) ∣ x := Int.gcd_dvd_left x (p : ℤ)
        rwa [h2] at this
    have hbez : x * Int.gcdA x (p : ℤ) + (p : ℤ) * Int.gcdB x (p : ℤ) = 1 := by
      have h := Int.gcd_eq_gcd_ab x (p : ℤ)
      rw [hgcd] at h
      push_cast at h
      exact h.symm
    set a : ℤ := Int.gcdA x (p : ℤ)
    set b : ℤ := Int.gcdB x (p : ℤ)
    refine ⟨!![b, a; -x, (p : ℤ)], !![1, -a * (p : ℤ); 0, 1], ?_, ?_, ?_⟩
    · have : (!![b, a; -x, (p : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
        simp [Matrix.det_fin_two]; linarith
      rw [this]; exact isUnit_one
    · simp [Matrix.det_fin_two]
    · rw [hgcd]
      simp only [Nat.cast_one, Int.ediv_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linarith [hbez]
      · have h := congrArg (fun t : ℤ => a * (p : ℤ) * t) hbez
        linarith [h]
      · ring
      · ring

end OMA.P_mo_346123

theorem OMA.solution : type_of% @OMA.S_mo_346123.main :=
  OMA.P_mo_346123.proof
