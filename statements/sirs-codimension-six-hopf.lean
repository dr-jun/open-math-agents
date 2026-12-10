import Mathlib

/-!
# Simultaneous vanishing of five Hopf focus values in the nonlinear SIRS model

Source: https://arxiv.org/abs/2609.38874, Conjecture 5.9 (Section 5.6.3), with reparametrization
and strict admissibility equations (30)-(32) (Pei Yu, Wanyue Tang and Yanni Zeng,
"A codimension-5 Hopf bifurcation yielding 5 limit cycles in a SIRS epidemic model with nonlinear
incidence rate").

For positive parameters `a, ξ, η, g, D > 0`, put `m = 1 + a + ξ`, `n = ξ + η`, `r = (g + 1) / a`,
`s = (1 + D) / g`, `X = a * g / ((a + 1) * (g + 1) + a * D)`, `K = n * g / η`, and `B = ξ / η`.
Shifting the positive Hopf equilibrium `(1, 1)` to `(0, 0)` gives the planar analytic vector field
`shiftedField a ξ η g D`. Strict admissibility (equation (32)) requires `A₂ > 0`, `A₃ > 0`, and
`A₁ ≠ 0`, where `A₁ = a * D - ξ * (g + 1)`, `A₂ = a * (D + g + 1) - g * (g + 1)`, and
`A₃ = g * (g + 1) - a * (D + 1)`.

Conjecture 5.9 asks whether there exists any strictly admissible tuple `(a, ξ, η, g, D)` at which
the first five Hopf focus values `v₁, ..., v₅` vanish simultaneously (equivalently, in complex
coordinates conjugating the linearization to `z ↦ i * ω * z` with `ω > 0`, a near-identity `C^12`
coordinate change puts the vector field into the formal Hopf normal form
`i * ω * z + ∑_{j=1}^5 c_j * z * |z|^{2j} + O(|z|^{12})` with `Re(c_j) = 0` for `j = 1, ..., 5`).
-/

namespace OMA.S_sirs_codimension_six_hopf

open scoped BigOperators

noncomputable section

/-- The normalized SIRS vector field of Yu, Tang and Zeng (equation (13) under reparametrization
(30)-(31)), shifted so that the positive equilibrium `(1, 1)` lies at `(0, 0)`. -/
def shiftedField (a ξ η g D : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let m := 1 + a + ξ
  let n := ξ + η
  let r := (g + 1) / a
  let s := (1 + D) / g
  let X := a * g / ((a + 1) * (g + 1) + a * D)
  let K := n * g / η
  let B := ξ / η
  let x := 1 + v 0
  let y := 1 + v 1
  ![K * x ^ m / (1 + B * x ^ n) * (X⁻¹ - x - s * y) - r * x, x - y]

/-- Strict admissibility conditions of equation (32) (Cases A and B combined). -/
def IsStrictlyAdmissible (a ξ η g D : ℝ) : Prop :=
  0 < a ∧ 0 < ξ ∧ 0 < η ∧ 0 < g ∧ 0 < D ∧
  0 < a * (D + g + 1) - g * (g + 1) ∧
  0 < g * (g + 1) - a * (D + 1) ∧
  a * D - ξ * (g + 1) ≠ 0

/-- Rotation by `i * ω` on `ℂ` as an `ℝ`-linear continuous operator. -/
def hopfRotation (ω : ℝ) : ℂ →L[ℝ] ℂ :=
  (LinearMap.mul ℝ ℂ (Complex.I * (ω : ℂ))).toContinuousLinearMap

/-- Existence of complex Hopf coordinates `L` (`ω > 0`) and a near-identity `C^12` transformation
`Φ` reducing `shiftedField` to formal Hopf normal form up to `O(‖z‖^12)` with vanishing real parts
on the first five resonant coefficients `c₁, ..., c₅`. -/
def IsVanishingHopfNormalForm (a ξ η g D : ℝ) : Prop :=
  ∃ (ω : ℝ) (L : ℂ ≃L[ℝ] (Fin 2 → ℝ)) (Φ : ℂ → ℂ) (c : Fin 5 → ℂ),
    0 < ω ∧
    HasFDerivAt (shiftedField a ξ η g D)
      (L.toContinuousLinearMap ∘L hopfRotation ω ∘L L.symm.toContinuousLinearMap) 0 ∧
    ContDiffAt ℝ 12 Φ 0 ∧
    Φ 0 = 0 ∧
    HasFDerivAt Φ (ContinuousLinearMap.id ℝ ℂ) 0 ∧
    (∀ j : Fin 5, (c j).re = 0) ∧
    Asymptotics.IsBigO (nhds (0 : ℂ))
      (fun z : ℂ =>
        (fderiv ℝ Φ z).inverse (L.symm (shiftedField a ξ η g D (L (Φ z)))) -
          (Complex.I * (ω : ℂ) * z +
            ∑ j : Fin 5, c j * z * (((‖z‖ ^ 2 : ℝ) : ℂ) ^ (j.1 + 1))))
      (fun z : ℂ => ‖z‖ ^ 12)

/-- Conjecture 5.9 of Yu, Tang and Zeng (arXiv:2609.38874): no strictly admissible parameter
tuple `(a, ξ, η, g, D)` has simultaneously vanishing first five Hopf focus values. -/
theorem main :
    ∀ a ξ η g D : ℝ,
      IsStrictlyAdmissible a ξ η g D → ¬ IsVanishingHopfNormalForm a ξ η g D := by
  sorry

end

end OMA.S_sirs_codimension_six_hopf
