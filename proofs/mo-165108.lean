import OMAStatements.S_mo_165108

namespace OMA.P_mo_165108

open OMA.S_mo_165108

private lemma proof : ∀ x y z : ℂ,
    F (x ^ 3) (y ^ 3) (z ^ 3) =
      ∏ i : Fin 3, ∏ j : Fin 3,
        (x + Complex.exp (2 * Real.pi * Complex.I / 3) ^ (i : ℕ) * y +
          Complex.exp (2 * Real.pi * Complex.I / 3) ^ (j : ℕ) * z) := by
  intro x y z
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω3 : ω ^ 3 = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have heq : (3 : ℕ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [heq, Complex.exp_two_pi_mul_I]
  have hωne : ω ≠ 1 := by
    intro h
    rw [show ω = Complex.exp (2 * Real.pi * Complex.I / 3) from rfl, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have him := congrArg Complex.im hn
    have him' : (2 * Real.pi / 3 : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      have h1 : (2 * ↑Real.pi * Complex.I / 3).im = 2 * Real.pi / 3 := by
        rw [show (2 : ℂ) * ↑Real.pi * Complex.I / 3 = ↑(2 * Real.pi / 3 : ℝ) * Complex.I by push_cast; ring]
        simp
      have h2 : ((n : ℂ) * (2 * ↑Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
        rw [show (n : ℂ) * (2 * ↑Real.pi * Complex.I) = ↑((n : ℝ) * (2 * Real.pi)) * Complex.I by push_cast; ring]
        simp
      rwa [h1, h2] at him
    have hreal : (1 : ℝ) = 3 * (n : ℝ) := by
      have := mul_right_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hpi)
        (show (1 : ℝ) * (2 * Real.pi) = 3 * (n : ℝ) * (2 * Real.pi) by linarith)
      exact this
    have hint : (1 : ℤ) = 3 * n := by exact_mod_cast hreal
    omega
  have hω2 : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
    rw [hω3, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hωne)
  have hω2' : ω ^ 2 = -ω - 1 := by linear_combination hω2
  have hω4 : ω ^ 4 = ω := by rw [show 4 = 3 + 1 by norm_num, pow_add, hω3]; ring
  have hω5 : ω ^ 5 = ω ^ 2 := by rw [show 5 = 3 + 2 by norm_num, pow_add, hω3]; ring
  have hω6 : ω ^ 6 = 1 := by rw [show 6 = 3 * 2 by norm_num, pow_mul, hω3]; norm_num
  have hω7 : ω ^ 7 = ω := by rw [show 7 = 6 + 1 by norm_num, pow_add, hω6]; ring
  have hω8 : ω ^ 8 = ω ^ 2 := by rw [show 8 = 6 + 2 by norm_num, pow_add, hω6]; ring
  have hω9 : ω ^ 9 = 1 := by rw [show 9 = 3 * 3 by norm_num, pow_mul, hω3]; norm_num
  have h3 : ∀ u v : ℂ, (u + v) * (u + ω * v) * (u + ω ^ 2 * v) = u ^ 3 + v ^ 3 := fun u v => by
    ring_nf
    simp only [hω3, hω2']
    ring
  rw [Finset.prod_comm]
  simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
  have hi0 : (x + y + z) * (x + ω * y + z) * (x + ω ^ 2 * y + z) = (x + z) ^ 3 + y ^ 3 := by
    rw [show x + y + z = (x + z) + y by ring,
        show x + ω * y + z = (x + z) + ω * y by ring,
        show x + ω ^ 2 * y + z = (x + z) + ω ^ 2 * y by ring]
    exact h3 (x + z) y
  have hi1 : (x + y + ω * z) * (x + ω * y + ω * z) * (x + ω ^ 2 * y + ω * z) = (x + ω * z) ^ 3 + y ^ 3 := by
    rw [show x + y + ω * z = (x + ω * z) + y by ring,
        show x + ω * y + ω * z = (x + ω * z) + ω * y by ring,
        show x + ω ^ 2 * y + ω * z = (x + ω * z) + ω ^ 2 * y by ring]
    exact h3 (x + ω * z) y
  have hi2 : (x + y + ω ^ 2 * z) * (x + ω * y + ω ^ 2 * z) * (x + ω ^ 2 * y + ω ^ 2 * z) =
      (x + ω ^ 2 * z) ^ 3 + y ^ 3 := by
    rw [show x + y + ω ^ 2 * z = (x + ω ^ 2 * z) + y by ring,
        show x + ω * y + ω ^ 2 * z = (x + ω ^ 2 * z) + ω * y by ring,
        show x + ω ^ 2 * y + ω ^ 2 * z = (x + ω ^ 2 * z) + ω ^ 2 * y by ring]
    exact h3 (x + ω ^ 2 * z) y
  rw [hi0, hi1, hi2]
  dsimp [F]
  ring_nf
  simp only [hω9, hω8, hω7, hω6, hω5, hω4, hω3, hω2']
  ring

end OMA.P_mo_165108

theorem OMA.solution : type_of% @OMA.S_mo_165108.main :=
  OMA.P_mo_165108.proof
