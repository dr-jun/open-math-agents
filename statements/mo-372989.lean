import Mathlib

/-!
# Degree bound for polynomial solutions of a hyperelliptic equation over `ℂ[z]`

Source: https://mathoverflow.net/questions/372989

The question asks for explicit degree bounds on solutions `(X, Y)` to a
hyperelliptic equation `Y^2 = A_n X^n + ⋯ + A_0` with `A_i ∈ ℂ[z]`.

Joseph Silverman's answer cites Proposition 8 of M. Hindry and J. H. Silverman,
*The canonical height and integral points on elliptic curves*, Invent. Math. 93
(1988), 419–450, which establishes that for polynomial solutions `X, Y ∈ ℂ[z]`
and `n ≥ 3` (genus `g ≥ 1`), writing `D_f ∈ ℂ[z]` for the discriminant of `f(X)`:

`deg(Y^(2(n-1)) / D_f) ≤ 4 n (n - 1) * (# of distinct roots of D_f(z))`.

Clearing the denominator gives the natural-degree inequality
`2 * (n - 1) * Y.natDegree ≤ D_f.natDegree + 4 * n * (n - 1) * D_f.roots.toFinset.card`.

Here `f` is taken monic (`f.Monic`), which rules out non-monic `SL₂(ℂ[z])`
transformations applied to high-height rational points on a positive-rank curve
over `ℂ(z)` (for instance, high multiples of `P = (0, z)` on `y^2 = x^3 - x + z^2`,
whose discriminant `4 - 27 z^4` is fixed while `deg(Y) → ∞`).
-/

namespace OMA.S_mo_372989

open Polynomial

theorem main :
    ∀ (f : Polynomial (Polynomial ℂ)),
      f.Monic →
      3 ≤ f.natDegree →
      f.discr ≠ 0 →
      ∀ (X Y : Polynomial ℂ),
        Y ^ 2 = f.eval X →
        Y ≠ 0 →
        2 * (f.natDegree - 1) * Y.natDegree ≤
          f.discr.natDegree +
            4 * f.natDegree * (f.natDegree - 1) * f.discr.roots.toFinset.card := by
  sorry

end OMA.S_mo_372989
