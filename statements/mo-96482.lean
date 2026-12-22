import Mathlib

/-!
# Actions of finite groups on exotic smooth manifolds of dimension > 4

Source: https://mathoverflow.net/questions/96482

Let `M₁` and `M₂` be two compact smooth `n`-manifolds (`n > 4`) that are
homeomorphic but not diffeomorphic. If a finite group `G` acts faithfully on
`M₁` by diffeomorphisms, must `G` also admit a faithful smooth action by
diffeomorphisms on `M₂`?

Conventions:
* Compact smooth `n`-manifolds are modeled on `EuclideanSpace ℝ (Fin n)` with
  `T2Space`, `SecondCountableTopology`, `CompactSpace`, `ChartedSpace`, and
  `IsManifold 𝓘(ℝ, E n) ∞`.
* A faithful smooth action of `G` on `M` is a group action `ρ : G → M → M` by
  smooth maps (`ContMDiff ∞`) such that `ρ` is injective (every non-identity
  element acts non-trivially). Since `ρ 1 = id` and `ρ (g * h) = ρ g ∘ ρ h`,
  each `ρ g` is automatically a diffeomorphism with smooth inverse `ρ g⁻¹`.
* `main` states the affirmative answer to the question.
-/

open Manifold
open scoped ContDiff

namespace OMA.S_mo_96482

/-- Euclidean `n`-space used as the model space for `n`-manifolds. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A group `G` acts faithfully by smooth diffeomorphisms on a smooth `n`-manifold `M`. -/
def HasFaithfulSmoothAction (n : ℕ) (G M : Type) [Group G]
    [TopologicalSpace M] [ChartedSpace (E n) M] : Prop :=
  ∃ ρ : G → M → M,
    (∀ x : M, ρ 1 x = x) ∧
    (∀ g h : G, ∀ x : M, ρ (g * h) x = ρ g (ρ h x)) ∧
    (∀ g : G, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ (ρ g)) ∧
    Function.Injective ρ

/-- Transfer of faithful finite-group smooth actions between homeomorphic but
non-diffeomorphic compact smooth manifolds of dimension `n > 4`. -/
theorem main :
    ∀ (n : ℕ), 4 < n →
    ∀ (M₁ M₂ : Type)
      [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁] [CompactSpace M₁]
      [ChartedSpace (E n) M₁] [IsManifold 𝓘(ℝ, E n) ∞ M₁]
      [TopologicalSpace M₂] [T2Space M₂] [SecondCountableTopology M₂] [CompactSpace M₂]
      [ChartedSpace (E n) M₂] [IsManifold 𝓘(ℝ, E n) ∞ M₂],
      Nonempty (M₁ ≃ₜ M₂) →
      IsEmpty (Diffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) M₁ M₂ ∞) →
      ∀ (G : Type) [Group G] [Finite G],
        HasFaithfulSmoothAction n G M₁ → HasFaithfulSmoothAction n G M₂ := by
  sorry

end OMA.S_mo_96482
