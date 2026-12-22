import Mathlib

/-!
# Maximum number of nodes in a complete intersection of two smooth hypersurfaces

Source: https://mathoverflow.net/questions/326941

The question asks how many nodes an intersection `Y` of two smooth hypersurfaces
of degrees `m` and `n` in `ℙ³` (with `m, n ≥ 5`) can have.

Jason Starr's answer analyzes the nodal complete intersection curves of type
`(m, n)` (whose maximum possible number of nodes is `m n (m + n - 2) / 2`) and
proves two concrete results over an algebraically closed field of characteristic `0`
(here `ℂ`):

1. **Lemma.** For any `m, n ≥ 1` and any tuple `(M₁, …, Mₘ, N₁, …, Nₙ)` of
   linear forms on `ℂ⁴` in *linearly general position* (every subset of at most
   `4` forms is linearly independent), the complete intersection curve
   `C = Zero(∏ Mᵢ, ∏ Nⱼ) ⊂ ℙ³(ℂ)` has singular locus consisting of exactly
   `m n (m + n - 2) / 2` points, each occurring as the intersection of either
   two `Mᵢ` and one `Nⱼ`, or one `Mᵢ` and two `Nⱼ` (with the remaining forms
   nonvanishing, so `C` is locally the transverse union of two lines, i.e., a node).
2. **Proposition.** When `m = n = ℓ` (in particular for `ℓ ≥ 5`), there exist
   homogeneous polynomials `F, G ∈ ℂ[x₀, x₁, x₂, x₃]` of degree `ℓ` in the pencil
   spanned by `∏ Mᵢ` and `∏ Nⱼ` whose zero loci in `ℙ³(ℂ)` are smooth
   hypersurfaces, whose intersection equals `C`, and whose singular locus consists
   of exactly `ℓ² (ℓ - 1)` such triple nodes.

The first conjunct also records that tuples in linearly general position exist
for every `m, n ≥ 1` (e.g., via Vandermonde vectors), ensuring non-vacuity.
-/

namespace OMA.S_mo_326941

open scoped BigOperators

/-- Linear form `∑ k, c k * X k` on `ℂ⁴` as a homogeneous degree-1 polynomial. -/
noncomputable def linearForm (c : Fin 4 → ℂ) : MvPolynomial (Fin 4) ℂ :=
  ∑ k : Fin 4, MvPolynomial.C (c k) * MvPolynomial.X k

/-- Product of a finite family of linear forms on `ℂ⁴`. -/
noncomputable def formProd {m : ℕ} (L : Fin m → (Fin 4 → ℂ)) : MvPolynomial (Fin 4) ℂ :=
  ∏ i : Fin m, linearForm (L i)

/-- A pair of families of linear forms `(M, N)` is in linearly general position if every
subset of at most `4` forms from the combined tuple is linearly independent over `ℂ`. -/
def InGeneralPosition {m n : ℕ} (M : Fin m → (Fin 4 → ℂ)) (N : Fin n → (Fin 4 → ℂ)) : Prop :=
  ∀ s : Finset (Fin m ⊕ Fin n), s.card ≤ 4 →
    LinearIndependent ℂ (fun i : s => Sum.elim M N i.1)

/-- Smoothness of a projective hypersurface `Zero(F) ⊂ ℙ³(ℂ)` by the Jacobian criterion. -/
def SmoothHypersurface (F : MvPolynomial (Fin 4) ℂ) : Prop :=
  ∀ p : Projectivization ℂ (Fin 4 → ℂ),
    MvPolynomial.eval p.rep F = 0 →
      ∃ k : Fin 4, MvPolynomial.eval p.rep (MvPolynomial.pderiv k F) ≠ 0

/-- A point `p ∈ ℙ³(ℂ)` is singular on `Zero(F, G)` when `F(p) = G(p) = 0` and the
two gradient vectors at `p` are linearly dependent (Jacobian rank `< 2`). -/
def SingularOnCurve (F G : MvPolynomial (Fin 4) ℂ) (p : Projectivization ℂ (Fin 4 → ℂ)) : Prop :=
  MvPolynomial.eval p.rep F = 0 ∧
    MvPolynomial.eval p.rep G = 0 ∧
      ¬ LinearIndependent ℂ
        ![fun k : Fin 4 => MvPolynomial.eval p.rep (MvPolynomial.pderiv k F),
          fun k : Fin 4 => MvPolynomial.eval p.rep (MvPolynomial.pderiv k G)]

/-- A point `p ∈ ℙ³(ℂ)` is a triple-hyperplane node of `Zero(∏ Mᵢ, ∏ Nⱼ)` if among the
forms `(Mᵢ, Nⱼ)`, precisely three vanish at `p` — either two `Mᵢ` and one `Nⱼ`, or one
`Mᵢ` and two `Nⱼ` — and all remaining forms are nonzero at `p`. -/
def IsTripleNode {m n : ℕ} (M : Fin m → (Fin 4 → ℂ)) (N : Fin n → (Fin 4 → ℂ))
    (p : Projectivization ℂ (Fin 4 → ℂ)) : Prop :=
  ∃ s : Finset (Fin m ⊕ Fin n), s.card = 3 ∧
    ((∃ i₁ i₂ j, i₁ ≠ i₂ ∧ s = {Sum.inl i₁, Sum.inl i₂, Sum.inr j}) ∨
     (∃ i j₁ j₂, j₁ ≠ j₂ ∧ s = {Sum.inl i, Sum.inr j₁, Sum.inr j₂})) ∧
    (∀ t ∈ s, MvPolynomial.eval p.rep (linearForm (Sum.elim M N t)) = 0) ∧
    (∀ t ∉ s, MvPolynomial.eval p.rep (linearForm (Sum.elim M N t)) ≠ 0)

theorem main :
    (∀ m n : ℕ, ∃ (M : Fin m → (Fin 4 → ℂ)) (N : Fin n → (Fin 4 → ℂ)),
      InGeneralPosition M N) ∧
    (∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
      ∀ (M : Fin m → (Fin 4 → ℂ)) (N : Fin n → (Fin 4 → ℂ)),
        InGeneralPosition M N →
        (∀ p : Projectivization ℂ (Fin 4 → ℂ),
          SingularOnCurve (formProd M) (formProd N) p ↔ IsTripleNode M N p) ∧
        ∃ S : Finset (Projectivization ℂ (Fin 4 → ℂ)),
          2 * S.card = m * n * (m + n - 2) ∧
          ∀ p, p ∈ S ↔ SingularOnCurve (formProd M) (formProd N) p) ∧
    (∀ ℓ : ℕ, 5 ≤ ℓ →
      ∀ (M N : Fin ℓ → (Fin 4 → ℂ)),
        InGeneralPosition M N →
        ∃ F G : MvPolynomial (Fin 4) ℂ,
          F.IsHomogeneous ℓ ∧ G.IsHomogeneous ℓ ∧
          F ∈ Submodule.span ℂ ({formProd M, formProd N} : Set (MvPolynomial (Fin 4) ℂ)) ∧
          G ∈ Submodule.span ℂ ({formProd M, formProd N} : Set (MvPolynomial (Fin 4) ℂ)) ∧
          SmoothHypersurface F ∧ SmoothHypersurface G ∧
          (∀ p : Projectivization ℂ (Fin 4 → ℂ),
            (MvPolynomial.eval p.rep F = 0 ∧ MvPolynomial.eval p.rep G = 0) ↔
              (MvPolynomial.eval p.rep (formProd M) = 0 ∧ MvPolynomial.eval p.rep (formProd N) = 0)) ∧
          (∀ p : Projectivization ℂ (Fin 4 → ℂ),
            SingularOnCurve F G p ↔ IsTripleNode M N p) ∧
          ∃ S : Finset (Projectivization ℂ (Fin 4 → ℂ)),
            S.card = ℓ ^ 2 * (ℓ - 1) ∧
            ∀ p, p ∈ S ↔ SingularOnCurve F G p) := by
  sorry

end OMA.S_mo_326941
