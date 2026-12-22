import Mathlib

/-!
# Sharp semiclassical Calderón–Vaillancourt bound in `S_δ`

Source: https://mathoverflow.net/questions/427058 (CC BY-SA 4.0)

For real-valued `h`-dependent symbols `a_h ∈ S_δ` (`0 ≤ δ ≤ 1/2`), the standard
Calderón–Vaillancourt theorem gives `‖Op_h(a_h)‖_{L² → L²} ≤ ‖a_h‖_{L^∞} + O(h^{1/2 - δ})`.
The question asks whether this error bound can be improved. The answer (via the Fefferman–Phong
inequality `Op_h(p) ≥ -C h²` for nonnegative symbols `p ∈ S` and the unitary rescaling
`(x, ξ) ↦ (h^δ x, h^δ ξ)` mapping `S_δ` to `S` with effective parameter `h^{1 - 2δ}`) gives the
sharper estimate `‖Op_h(a_h)‖_{L² → L²} ≤ ‖a_h‖_{L^∞} + C h^{2 - 4δ}` for real-valued symbols.

We define Weyl quantization by its exact iterated Bochner integral on Schwartz functions
(integrating first in `y`, then in `ξ`) and require `MemLp` on the output so the `L²` norm is
never vacuous.
-/

namespace OMA.S_mo_427058

open MeasureTheory
open scoped ContDiff RealInnerProductSpace SchwartzMap

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Phase (d : ℕ) := Space d × Space d

/-- Real-valued symbols with derivatives bounded by `C k * h ^ (-δ * k)`. -/
def InSymbolClass {d : ℕ} (δ : ℝ) (C : ℕ → ℝ) (h : ℝ) (a : Phase d → ℝ) : Prop :=
  ContDiff ℝ ∞ a ∧ ∀ k : ℕ, ∀ z : Phase d,
    ‖iteratedFDeriv ℝ k a z‖ ≤ C k * Real.rpow h (-δ * (k : ℝ))

/-- The `L^∞` norm of a bounded real-valued symbol. -/
noncomputable def supNorm {d : ℕ} (a : Phase d → ℝ) : ℝ :=
  sSup (Set.range fun z : Phase d => |a z|)

/-- The `L²` norm of a complex-valued function on `ℝ^d`. -/
noncomputable def l2Norm {d : ℕ} (u : Space d → ℂ) : ℝ :=
  Real.sqrt (∫ x : Space d, ‖u x‖ ^ 2)

/-- Semiclassical Weyl quantization on Schwartz functions (iterated integral: `y` then `ξ`). -/
noncomputable def weylOp {d : ℕ} (h : ℝ) (a : Phase d → ℝ)
    (u : 𝓢(Space d, ℂ)) (x : Space d) : ℂ :=
  ((1 : ℂ) / ((2 * Real.pi * h : ℝ) : ℂ) ^ d) *
    ∫ ξ : Space d, ∫ y : Space d,
      Complex.exp (Complex.I * ((⟪x - y, ξ⟫ / h : ℝ) : ℂ)) *
        (a ((1 / 2 : ℝ) • (x + y), ξ) : ℂ) * u y

/-- For real symbols in `S_δ` (`0 ≤ δ ≤ 1/2`), `‖Op_h(a_h)‖_{L² → L²} ≤ ‖a_h‖_{L^∞} + K h^{2 - 4δ}`
uniformly for `h ∈ (0, 1]`, with `K` depending only on `d`, `δ`, and the seminorm bounds `C`. -/
theorem main :
    ∀ (d : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 2 → ∀ C : ℕ → ℝ, (∀ k : ℕ, 0 ≤ C k) →
      ∃ K : ℝ, 0 ≤ K ∧
        ∀ a : ℝ → Phase d → ℝ,
          (∀ h : ℝ, 0 < h → h ≤ 1 → InSymbolClass δ C h (a h)) →
          ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ u : 𝓢(Space d, ℂ),
            MemLp (weylOp h (a h) u) 2 volume ∧
              l2Norm (weylOp h (a h) u) ≤
                (supNorm (a h) + K * Real.rpow h (2 - 4 * δ)) * l2Norm u := by
  sorry

end OMA.S_mo_427058
