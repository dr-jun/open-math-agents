import OMAStatements.S_mo_453827

namespace OMA.P_mo_453827

open OMA.S_mo_453827

private lemma proof : ∀ x : ℝ, |x| < 1 →
    HasDerivAt mollifier ((-2 * x) / (1 - x ^ 2) ^ 2 * mollifier x) x := by
  intro x hx
  have hlt : -1 < x ∧ x < 1 := abs_lt.mp hx
  have hne : 1 - x ^ 2 ≠ 0 := by nlinarith
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun y : ℝ => -1 / (1 - y ^ 2)) ((-2 * x) / (1 - x ^ 2) ^ 2) x :=
    ((hasDerivAt_const x (-1 : ℝ)).div h1 hne).congr_deriv (by field_simp [hne]; ring)
  have h3 : HasDerivAt (fun y : ℝ => Real.exp (-1 / (1 - y ^ 2)))
      ((-2 * x) / (1 - x ^ 2) ^ 2 * Real.exp (-1 / (1 - x ^ 2))) x :=
    h2.exp.congr_deriv (by ring)
  have hev : mollifier =ᶠ[nhds x] fun y : ℝ => Real.exp (-1 / (1 - y ^ 2)) := by
    have hopen : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp [mollifier, hy]
  have hmx : mollifier x = Real.exp (-1 / (1 - x ^ 2)) := by simp [mollifier, hx]
  rw [hmx]
  exact h3.congr_of_eventuallyEq hev

end OMA.P_mo_453827

theorem OMA.solution : type_of% @OMA.S_mo_453827.main :=
  OMA.P_mo_453827.proof
