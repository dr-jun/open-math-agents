import Mathlib

/-!
# Geodesic nets in simple manifolds

Source: https://mathoverflow.net/questions/511201

A simple Riemannian manifold is a compact Riemannian manifold with boundary
`(M, g)` such that all geodesics are minimizing, have no conjugate points, and
the boundary is strictly convex (positive second fundamental form).

A geodesic net is an embedded finite nonempty graph in the interior of `M` such
that each edge is a non-constant geodesic segment and at every vertex the
outgoing edge directions do not lie in an open hemisphere (every nonzero tangent
vector has nonpositive inner product with some incident edge direction).

The question asks whether every simple Riemannian manifold has no geodesic nets.
The accepted answer (May 2026) proves the answer is **no**, constructing a
simple 4-ball (obtained by deforming an equatorial 4-disk in `S⁴` around the
spherical 1-skeleton of a regular 4-simplex in `S³ ⊂ S⁴` and conformally
thickening a thin collar near the boundary). Accordingly, `main` states the
existence of a simple Riemannian manifold of dimension `d ≥ 2` containing a
geodesic net; a disproof shows that no simple manifold contains a geodesic net.

Model notes:
* To state smoothness and strict convexity of `∂M` cleanly without boundary
  exit issues, `M = {x ∈ N | 0 ≤ ρ x}` sits as a compact codimension-0
  submanifold with boundary inside a smooth boundaryless `d`-manifold `(N, g)`,
  where `ρ : N → ℝ` is a smooth defining function with `dρ ≠ 0` on `{ρ = 0}`.
* Geodesics are smooth constant-speed curves that locally minimize energy.
* Absence of conjugate points is expressed by strict positivity of the second
  variation of energy for every nontrivial smooth proper variation vanishing at
  the endpoints.
* Strict convexity of `∂M` says `(ρ ∘ γ)''(0) < 0` for every non-constant
  geodesic `γ` of `(N, g)` tangent to `∂M` at `t = 0`.
-/

open MeasureTheory Set
open scoped Manifold ContDiff

namespace OMA.S_mo_511201

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev SmoothMetric (d : ℕ) (N : Type) [TopologicalSpace N]
    [ChartedSpace (Euc d) N] [IsManifold (𝓡 d) ∞ N] :=
  Bundle.ContMDiffRiemannianMetric (𝓡 d) ∞ (Euc d) (TangentSpace (𝓡 d) (M := N))

/-- Velocity vector of a curve `γ : ℝ → N` at `t`. -/
noncomputable def vel {d : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Euc d) N] [IsManifold (𝓡 d) ∞ N]
    (γ : ℝ → N) (t : ℝ) : TangentSpace (𝓡 d) (γ t) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 d) γ t (1 : ℝ)

/-- Riemannian energy of `γ` over `[a, b]`. -/
noncomputable def energy {d : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Euc d) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothMetric d N) (γ : ℝ → N) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, g.inner (γ t) (vel γ t) (vel γ t)

/-- Riemannian length of `γ` over `[a, b]`. -/
noncomputable def curveLength {d : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Euc d) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothMetric d N) (γ : ℝ → N) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, Real.sqrt (g.inner (γ t) (vel γ t) (vel γ t))

/-- `γ` is a smooth constant-speed non-constant geodesic segment on `[a, b]` in `(N, g)`. -/
def IsGeodesicOn {d : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Euc d) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothMetric d N) (γ : ℝ → N) (a b : ℝ) : Prop :=
  a < b ∧
  ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ γ ∧
  (∃ c : ℝ, 0 < c ∧ ∀ t, g.inner (γ t) (vel γ t) (vel γ t) = c) ∧
  ∀ t₀ ∈ Icc a b, ∃ δ : ℝ, 0 < δ ∧
    ∀ σ : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ σ →
      σ (t₀ - δ) = γ (t₀ - δ) → σ (t₀ + δ) = γ (t₀ + δ) →
      energy g γ (t₀ - δ) (t₀ + δ) ≤ energy g σ (t₀ - δ) (t₀ + δ)

/-- The region `M = {x ∈ N | 0 ≤ ρ x}` is a simple compact Riemannian manifold with boundary. -/
def IsSimpleDomain {d : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Euc d) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothMetric d N) (ρ : N → ℝ) : Prop :=
  ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ ρ ∧
  IsCompact {x : N | 0 ≤ ρ x} ∧
  (∃ x : N, 0 < ρ x) ∧
  (∀ x : N, ρ x = 0 → mfderiv (𝓡 d) 𝓘(ℝ, ℝ) ρ x ≠ 0) ∧
  -- Strict convexity of the boundary (positive second fundamental form).
  (∀ (γ : ℝ → N), IsGeodesicOn g γ (-1) 1 →
    ρ (γ 0) = 0 → deriv (ρ ∘ γ) 0 = 0 →
    deriv (deriv (ρ ∘ γ)) 0 < 0) ∧
  -- Every geodesic segment in `M` is globally minimizing in `M`.
  (∀ (γ : ℝ → N) (a b : ℝ), IsGeodesicOn g γ a b →
    (∀ t ∈ Icc a b, 0 ≤ ρ (γ t)) →
    ∀ σ : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ σ →
      (∀ t ∈ Icc a b, 0 ≤ ρ (σ t)) →
      σ a = γ a → σ b = γ b →
      curveLength g γ a b ≤ curveLength g σ a b) ∧
  -- Every geodesic segment in `M` has no conjugate points (positive second variation of energy).
  (∀ (γ : ℝ → N) (a b : ℝ), IsGeodesicOn g γ a b →
    (∀ t ∈ Icc a b, 0 ≤ ρ (γ t)) →
    ∀ Γ : ℝ × ℝ → N, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 d) ∞ Γ →
      (∀ t, Γ (0, t) = γ t) →
      (∀ s, Γ (s, a) = γ a ∧ Γ (s, b) = γ b) →
      (∃ t ∈ Ioo a b, vel (d := d) (fun s => Γ (s, t)) 0 ≠ 0) →
      0 < deriv (deriv (fun s => energy g (fun t => Γ (s, t)) a b)) 0)

/-- `M = {x ∈ N | 0 ≤ ρ x}` contains an embedded finite nonempty geodesic net in its interior. -/
def HasGeodesicNet {d : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Euc d) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothMetric d N) (ρ : N → ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V)
    (pos : V → N) (edge : V → V → ℝ → N),
    (∃ u v : V, G.Adj u v) ∧
    (∀ u : V, ∃ w : V, G.Adj u w) ∧
    Function.Injective pos ∧
    (∀ u : V, 0 < ρ (pos u)) ∧
    (∀ u v : V, G.Adj u v →
      IsGeodesicOn g (edge u v) 0 1 ∧
      edge u v 0 = pos u ∧
      edge u v 1 = pos v ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < ρ (edge u v t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, edge v u t = edge u v (1 - t))) ∧
    -- Embeddedness: open edges avoid vertices and distinct edges do not cross in their interiors.
    (∀ u v : V, G.Adj u v → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w : V, edge u v t ≠ pos w) ∧
    (∀ u v u' v' : V, G.Adj u v → G.Adj u' v' →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1,
      edge u v t = edge u' v' t' →
        (u = u' ∧ v = v' ∧ t = t') ∨ (u = v' ∧ v = u' ∧ t = 1 - t')) ∧
    -- No open hemisphere contains all outgoing edge directions at any vertex.
    (∀ u : V, ∀ ξ : TangentSpace (𝓡 d) (pos u), ξ ≠ 0 →
      ∃ w : V, G.Adj u w ∧
        ∃ h0 : edge u w 0 = pos u,
          g.inner (pos u) (h0 ▸ vel (edge u w) 0) ξ ≤ 0)

/-- There exists a simple compact Riemannian manifold with boundary of dimension `d ≥ 2`
that contains a geodesic net in its interior. -/
theorem main :
    ∃ (d : ℕ) (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : SecondCountableTopology N) (_ : ChartedSpace (Euc d) N)
      (_ : IsManifold (𝓡 d) ∞ N) (g : SmoothMetric d N) (ρ : N → ℝ),
      2 ≤ d ∧ IsSimpleDomain g ρ ∧ HasGeodesicNet g ρ := by
  sorry

end OMA.S_mo_511201
