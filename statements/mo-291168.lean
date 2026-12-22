import Mathlib

/-!
# Spectrum of the discrete magnetic Laplacian on `ℓ²(ℤ²)`

Source: https://mathoverflow.net/questions/291168

The question defines the discrete magnetic Laplacian on `ℓ²(ℤ²)`:
```
(Δ_{α, λ} ψ)(n₁, n₂) =
  e^{-i π α n₂} ψ(n₁ + 1, n₂) + e^{i π α n₂} ψ(n₁ - 1, n₂) +
  λ (e^{i π α n₁} ψ(n₁, n₂ + 1) + e^{-i π α n₁} ψ(n₁, n₂ - 1))
```
for irrational `α` and `λ > 0`. It notes that the operator has no point spectrum and
that at `λ = 1` its spectrum has Lebesgue measure zero (so is purely singular continuous),
and asks when the spectrum is absolutely continuous or singular continuous depending on `λ`.

We construct `Δ_{α, λ}` rigorously as a bounded linear operator on `lp (fun _ : ℤ × ℤ => ℂ) 2`
using four unitary magnetic shift operators, and state its self-adjointness, absence of
point spectrum for all irrational `α` and `λ > 0`, and zero Lebesgue measure of the real
spectrum at the critical coupling `λ = 1` (the full classification of absolutely continuous
versus singular continuous spectrum across all `λ` and irrational `α` is noted in the
question and its answer for `λ < 1` and Liouville `α` with `λ > 1`).
-/

namespace OMA.S_mo_291168

open MeasureTheory Complex

noncomputable abbrev H := lp (fun _ : ℤ × ℤ => ℂ) 2

/-- A magnetic translation operator sending `ψ` to `p ↦ phase p * ψ (shift p)`,
where `shift` is a bijection of `ℤ × ℤ` and `phase` takes unit-modulus values. -/
noncomputable def magShift (shift : ℤ × ℤ ≃ ℤ × ℤ) (phase : ℤ × ℤ → ℂ)
    (hphase : ∀ p, ‖phase p‖ = 1) : H →ₗᵢ[ℂ] H where
  toFun ψ :=
    ⟨fun p => phase p * ψ (shift p), by
      refine memℓp_gen ?_
      have h := ((lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).comp_injective
        shift.injective
      refine h.congr fun p => ?_
      simp [hphase p]⟩
  map_add' ψ φ := by
    ext p
    change phase p * (ψ (shift p) + φ (shift p)) =
      phase p * ψ (shift p) + phase p * φ (shift p)
    ring
  map_smul' c ψ := by
    ext p
    change phase p * (c * ψ (shift p)) = c * (phase p * ψ (shift p))
    ring
  norm_map' ψ := by
    have hnorm_eq : ∀ p, ‖phase p * ψ (shift p)‖ = ‖ψ (shift p)‖ := by
      intro p
      simp [hphase p]
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    congr 1
    calc
      ∑' p : ℤ × ℤ, ‖phase p * ψ (shift p)‖ ^ (2 : ENNReal).toReal
          = ∑' p : ℤ × ℤ, ‖ψ (shift p)‖ ^ (2 : ENNReal).toReal := by
            congr 1; ext p; rw [hnorm_eq p]
      _ = ∑' p : ℤ × ℤ, ‖ψ p‖ ^ (2 : ENNReal).toReal :=
            Equiv.tsum_eq shift (fun p => ‖ψ p‖ ^ (2 : ENNReal).toReal)

/-- Shift `p ↦ (p.1 + dx, p.2 + dy)` as a bijection of `ℤ × ℤ`. -/
def intShift (dx dy : ℤ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 + dx, p.2 + dy)
  invFun p := (p.1 - dx, p.2 - dy)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv p := by ext <;> dsimp <;> omega

/-- The discrete magnetic Laplacian `Δ_{α, λ}` on `ℓ²(ℤ²)`. -/
noncomputable def magneticLaplacian (α lam : ℝ) : H →L[ℂ] H :=
  let t1 := magShift (intShift 1 0)
    (fun p => Complex.exp ((-(Real.pi * α * (p.2 : ℝ)) : ℝ) * Complex.I))
    (fun p => Complex.norm_exp_ofReal_mul_I (-(Real.pi * α * (p.2 : ℝ))))
  let t2 := magShift (intShift (-1) 0)
    (fun p => Complex.exp (((Real.pi * α * (p.2 : ℝ)) : ℝ) * Complex.I))
    (fun p => Complex.norm_exp_ofReal_mul_I (Real.pi * α * (p.2 : ℝ)))
  let t3 := magShift (intShift 0 1)
    (fun p => Complex.exp (((Real.pi * α * (p.1 : ℝ)) : ℝ) * Complex.I))
    (fun p => Complex.norm_exp_ofReal_mul_I (Real.pi * α * (p.1 : ℝ)))
  let t4 := magShift (intShift 0 (-1))
    (fun p => Complex.exp ((-(Real.pi * α * (p.1 : ℝ)) : ℝ) * Complex.I))
    (fun p => Complex.norm_exp_ofReal_mul_I (-(Real.pi * α * (p.1 : ℝ))))
  t1.toContinuousLinearMap + t2.toContinuousLinearMap +
    (lam : ℂ) • (t3.toContinuousLinearMap + t4.toContinuousLinearMap)

theorem main :
    ∀ (α lam : ℝ), Irrational α → 0 < lam →
      IsSelfAdjoint (magneticLaplacian α lam) ∧
      (∀ (μ : ℂ) (ψ : H), magneticLaplacian α lam ψ = μ • ψ → ψ = 0) ∧
      (lam = 1 →
        volume (Complex.re '' spectrum ℂ (magneticLaplacian α lam)) = 0) := by
  sorry

end OMA.S_mo_291168
