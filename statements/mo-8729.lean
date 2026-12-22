import Mathlib

/-!
# Are the C(S^n, S^n)'s homeomorphic?

Source: https://mathoverflow.net/questions/8729
Credit: Hydrogen

Question: let `m, n > 1`. Is it true that `C(S^m, S^m)` and `C(S^n, S^n)` are homeomorphic,
both endowed with the sup metric (equivalently, the compact-open topology)?

Formalization notes:
* `Sphere n` is the unit `n`-sphere in Euclidean space `ℝ^(n+1)`
  (`EuclideanSpace ℝ (Fin (n + 1))`).
* `C(Sphere n, Sphere n)` is Mathlib's `ContinuousMap`, endowed with the compact-open topology.
  Since `Sphere n` is compact, the compact-open topology coincides with the topology induced by
  the uniform (sup) metric.
* The source asks a yes/no question; `main` states the affirmative answer (for all `m, n > 1`,
  `C(S^m, S^m)` and `C(S^n, S^n)` are homeomorphic), and a disproof answers no.
-/

namespace OMA.S_mo_8729

/-- The unit `n`-sphere in Euclidean space `ℝ^(n+1)`. -/
abbrev Sphere (n : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- Affirmative reading of MathOverflow 8729: for all `m, n > 1`, the mapping spaces
`C(S^m, S^m)` and `C(S^n, S^n)` (with the compact-open topology) are homeomorphic. -/
theorem main :
    ∀ m n : ℕ, 1 < m → 1 < n →
      Nonempty (C(Sphere m, Sphere m) ≃ₜ C(Sphere n, Sphere n)) := by
  sorry

end OMA.S_mo_8729
