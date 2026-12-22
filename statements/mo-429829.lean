import Mathlib

/-!
# Tangent cones at zero and infinity to minimal hypersurfaces

Source: https://mathoverflow.net/questions/429829

Let `n ≥ 2` and let `M^n ⊂ ℝ^{n+1}` be a smooth minimal hypersurface with
`0 ∈ M` and finite `n`-dimensional area growth
`limsup_{R → ∞} R⁻ⁿ Hⁿ(M ∩ B_R) < ∞`.
The monotonicity formula implies that the density ratio
`r ↦ r⁻ⁿ Hⁿ(M ∩ B_r)` is nondecreasing in `r > 0`, so if `C₀` is a tangent cone
to `M` at `0` (obtained by blowing up `r⁻¹ M` as `r → 0⁺`) and `C_∞` is a
tangent cone at infinity (obtained by blowing down `r⁻¹ M` as `r → ∞`), then
`Hⁿ(C₀ ∩ B₁) ≤ Hⁿ(C_∞ ∩ B₁)`.

Conventions:
* Ambient space is `E (n + 1) = EuclideanSpace ℝ (Fin (n + 1))`, with area
  measured by `n`-dimensional Hausdorff measure `Measure.hausdorffMeasure n`.
* `MinimalHypersurface n M` expresses that `M` is locally around every point
  the image of an orthonormal smooth `n`-dimensional patch `f : E n → E (n + 1)`
  with zero normal mean curvature trace.
* A cone `C ⊆ E (n + 1)` is a set invariant under multiplication by positive
  reals, and `IsBlowupCone`/`IsBlowdownCone` record pointwise convergence of
  the ball area ratios `r⁻ⁿ Hⁿ(M ∩ B_r)` along a sequence of scales tending to
  `0⁺` or `+∞` to `Hⁿ(C ∩ B₁)`.
* `main` states the monotonicity inequality `Hⁿ(C₀ ∩ B₁) ≤ Hⁿ(C_∞ ∩ B₁)`
  asserted in equation (1) of the post.
-/

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace OMA.S_mo_429829

/-- Euclidean `m`-space. -/
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- A smooth local orthonormal parametrization of `M` near `x`. -/
def OrthonormalPatch {n m : ℕ} (M : Set (E m)) (x : E m) (f : E n → E m) : Prop :=
  f 0 = x ∧ Isometry (fderiv ℝ f 0) ∧
    ∃ U : Set (E n), IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      Topology.IsEmbedding (U.domRestrict f) ∧ f '' U ⊆ M ∧ f '' U ∈ 𝓝[M] x

/-- `M ⊂ ℝ^{n+1}` is a smooth minimal hypersurface (vanishing normal mean curvature trace). -/
def MinimalHypersurface (n : ℕ) (M : Set (E (n + 1))) : Prop :=
  ∀ x ∈ M, ∃ f : E n → E (n + 1), OrthonormalPatch M x f ∧
    ∀ v : E (n + 1), (∀ w : E n, ⟪v, fderiv ℝ f 0 w⟫_ℝ = 0) →
      ∑ i : Fin n, ⟪v, fderiv ℝ (fderiv ℝ f) 0
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)⟫_ℝ = 0

/-- A subset of `ℝ^{n+1}` invariant under positive dilations. -/
def IsCone {m : ℕ} (C : Set (E m)) : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ x ∈ C, t • x ∈ C

/-- `n`-dimensional area ratio `r⁻ⁿ Hⁿ(S ∩ B_r)` around the origin. -/
noncomputable def areaRatio (n : ℕ) (S : Set (E (n + 1))) (r : ℝ) : ENNReal :=
  ENNReal.ofReal (r ^ (-(n : ℤ))) *
    Measure.hausdorffMeasure (n : ℝ) (S ∩ Metric.ball 0 r)

/-- Monotonicity inequality (1) between tangent cones at `0` and `∞`. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (M C₀ Cinf : Set (E (n + 1))),
      0 ∈ M →
      IsClosed M →
      MinimalHypersurface n M →
      limsup (fun R : ℝ => areaRatio n M R) atTop < ⊤ →
      IsCone C₀ → IsCone Cinf →
      (∃ r : ℕ → ℝ, (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧
        Tendsto (fun k => areaRatio n M (r k)) atTop
          (𝓝 (Measure.hausdorffMeasure (n : ℝ) (C₀ ∩ Metric.ball 0 1)))) →
      (∃ R : ℕ → ℝ, (∀ k, 0 < R k) ∧ Tendsto R atTop atTop ∧
        Tendsto (fun k => areaRatio n M (R k)) atTop
          (𝓝 (Measure.hausdorffMeasure (n : ℝ) (Cinf ∩ Metric.ball 0 1)))) →
      Measure.hausdorffMeasure (n : ℝ) (C₀ ∩ Metric.ball 0 1) ≤
        Measure.hausdorffMeasure (n : ℝ) (Cinf ∩ Metric.ball 0 1) := by
  sorry

end OMA.S_mo_429829
