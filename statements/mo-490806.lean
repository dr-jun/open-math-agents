import Mathlib

/-!
# Homeomorphic smooth manifolds with no smooth homeomorphism

Source: https://mathoverflow.net/questions/490806 (CC BY-SA 4.0)

Question: do there exist closed connected smooth `n`-manifolds `M` and `N` that are homeomorphic,
yet there is no smooth homeomorphism `M → N`? (Here a smooth homeomorphism is a homeomorphism
whose forward map is `C^∞`; exotic spheres do not provide examples.)

Answer (cited on MathOverflow 490806, from *Compositio Math.* 29 (1974), no. 3, p. 253,
C^∞ Hauptvermutung): yes, there exists a closed connected smooth manifold homeomorphic to `𝕋⁶`
that admits no smooth homeomorphism to `𝕋⁶`. `main` states this existence result.
-/

namespace OMA.S_mo_490806

open scoped ContDiff Manifold

/-- There exist closed connected smooth `n`-manifolds `M` and `N` (compact, Hausdorff,
second-countable, without boundary) that are homeomorphic, with no `C^∞` homeomorphism `M → N`. -/
theorem main :
    ∃ (n : ℕ) (M N : Type)
      (_ : TopologicalSpace M) (_ : CompactSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : ConnectedSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : TopologicalSpace N) (_ : CompactSpace N) (_ : T2Space N)
      (_ : SecondCountableTopology N) (_ : ConnectedSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : IsManifold (𝓡 n) ∞ N),
      Nonempty (M ≃ₜ N) ∧
        ¬ ∃ f : M ≃ₜ N, ContMDiff (𝓡 n) (𝓡 n) ∞ f := by
  sorry

end OMA.S_mo_490806
