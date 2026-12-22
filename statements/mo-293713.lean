import Mathlib

/-!
# Classical subspaces of non-discrete Banach lattices

Source: https://mathoverflow.net/questions/293713

The question notes that Tsirelson's space (with its 1-unconditional basis viewed as a
discrete Banach lattice) contains no isomorphic copy of `ℓ_p` (`1 ≤ p < ∞`) or `c₀`,
and asks whether a Banach lattice that is *not discrete* must contain a classical
sequence space `ℓ_p` (`1 ≤ p < ∞`) or `c₀` as a closed subspace. In the comments the
author clarifies that subspaces (not necessarily sublattices) are intended.

We formalize real Banach lattices as complete normed real vector lattices satisfying
`|x| ≤ |y| → ‖x‖ ≤ ‖y‖`, define atoms and discreteness (every strictly positive element
dominates an atom), define `c₀` as the closed subspace of null sequences inside `ℓ^∞`,
and state the affirmative reading: every non-discrete real Banach lattice contains a
closed subspace linearly homeomorphic to `c₀` or `ℓ_p` for some `1 ≤ p < ∞`.
-/

namespace OMA.S_mo_293713

open Filter Topology

/-- Axioms characterizing a real Banach lattice structure on a type `E`. -/
def IsBanachLattice (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] : Prop :=
  (∀ x y z : E, x ≤ y → x + z ≤ y + z) ∧
  (∀ (c : ℝ) (x : E), 0 ≤ c → 0 ≤ x → 0 ≤ c • x) ∧
  (∀ x y : E, x ⊔ (-x) ≤ y ⊔ (-y) → ‖x‖ ≤ ‖y‖)

/-- An atom in a vector lattice: a strictly positive element whose order interval `[0, a]`
consists solely of scalar multiples of `a`. -/
def IsLatticeAtom {E : Type} [AddCommGroup E] [Module ℝ E] [Lattice E] (a : E) : Prop :=
  0 < a ∧ ∀ x : E, 0 ≤ x → x ≤ a → ∃ c : ℝ, x = c • a

/-- A vector lattice is discrete (atomic) if every strictly positive element dominates an atom. -/
def IsDiscrete {E : Type} [AddCommGroup E] [Module ℝ E] [Lattice E] : Prop :=
  ∀ x : E, 0 < x → ∃ a : E, IsLatticeAtom a ∧ a ≤ x

/-- The classical sequence space `c₀` realized as a subspace of `ℓ^∞(ℕ, ℝ)`. -/
def c0Subspace : Submodule ℝ (lp (fun _ : ℕ => ℝ) ⊤) where
  carrier := {x | Tendsto (fun n : ℕ => x n) atTop (nhds 0)}
  add_mem' hx hy := by simpa using hx.add hy
  zero_mem' := tendsto_const_nhds
  smul_mem' c x hx := by simpa using hx.const_smul c

/-- `E` contains a closed linear subspace isomorphic (as a real Banach space) to `c₀`
or to `ℓ_p(ℕ, ℝ)` for some `1 ≤ p < ∞`. -/
def HasClassicalSubspace (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  (∃ S : Submodule ℝ E, IsClosed (S : Set E) ∧ Nonempty (S ≃L[ℝ] c0Subspace)) ∨
  (∃ (p : ENNReal) (hp : 1 ≤ p), p ≠ ⊤ ∧
    letI : Fact (1 ≤ p) := ⟨hp⟩
    ∃ S : Submodule ℝ E, IsClosed (S : Set E) ∧
      Nonempty (S ≃L[ℝ] lp (fun _ : ℕ => ℝ) p))

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Lattice E],
      IsBanachLattice E → ¬ @IsDiscrete E _ _ _ → HasClassicalSubspace E := by
  sorry

end OMA.S_mo_293713
