import OMAStatements.S_mo_413403

namespace OMA.P_mo_413403

private lemma proof : ∀ (a z₀ : ℂ) (lo hi : ℝ) (f : ℝ → ℂ)
    (hz : (∫ t in lo..hi, Complex.exp (a * ((t : ℂ) - z₀)) * f t) = 0),
    ∀ z : ℂ, (∫ t in lo..hi, Complex.exp (a * ((t : ℂ) - z)) * f t) = 0 := by
  intro a z₀ lo hi f hz z
  have hcongr : (fun t : ℝ => Complex.exp (a * ((t : ℂ) - z)) * f t) =
      fun t : ℝ => Complex.exp (a * (z₀ - z)) * (Complex.exp (a * ((t : ℂ) - z₀)) * f t) := by
    funext t
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [hcongr, intervalIntegral.integral_const_mul, hz, mul_zero]

end OMA.P_mo_413403

theorem OMA.solution : type_of% @OMA.S_mo_413403.main :=
  OMA.P_mo_413403.proof
