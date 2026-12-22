import Mathlib

/-!
# About isometric Banach algebra isomorphisms and WAP functionals

Source: https://mathoverflow.net/questions/443705
Credit: Hydrogen

Background from the source: let `B` be a Banach algebra and `A ⊆ B` a subalgebra. Say `A` is a
*large subalgebra* of `B` (and `B` is a *small extension* of `A`) if every Hahn–Banach extension
of a weakly almost periodic (WAP) functional `f ∈ wap(A)` to `B` is weakly almost periodic on `B`.

Question 2 (for `A = ℓ¹(S)` with `S` a discrete cancellative semigroup, paired with `c₀(S)`):
does there exist a reflexive Banach space `E` and a weak*-continuous isometric algebra
embedding `π : ℓ¹(S) → B(E)` such that `B(E)` is a small extension of `π(ℓ¹(S))`?

Formalization notes:
* A bounded functional `f : B →L[ℂ] ℂ` is weakly almost periodic (`IsWAP`) if the image of the
  closed unit ball `{a : B | ‖a‖ ≤ 1}` under `a ↦ (x ↦ f (a * x))` is relatively compact in the
  weak topology (`WeakSpace ℂ (StrongDual ℂ B)`).
* `SmallExtension B A` states that every norm-preserving extension `g : StrongDual ℂ B` of any
  `f : StrongDual ℂ A` with `IsWAP f` satisfies `IsWAP g`.
* For a discrete cancellative semigroup `S`, `ℓ¹(S)` is modelled as `lp (fun _ : S => ℂ) 1` with
  convolution multiplication `(a * b) t = ∑' (p : S × S), if p.1 * p.2 = t then a p.1 * b p.2 else 0`.
* `E` is reflexive when the canonical evaluation map `E → E**` is surjective.
* `main` states the existence of an infinite discrete cancellative semigroup `S`, a reflexive
  Banach space `E`, and a weak*-to-WOT continuous isometric algebra homomorphism
  `π : ℓ¹(S) → B(E)` making `B(E)` a small extension of `π(ℓ¹(S))` (with the `ℓ¹` norm carried by
  `π` onto the range). Requiring `Infinite S` excludes trivial finite examples such as `S = 1`,
  `E = ℂ`, and forces `E` to be infinite-dimensional.
-/

namespace OMA.S_mo_443705

open Filter Topology

/-- Left translate `L_a f : x ↦ f (a * x)` of a continuous linear functional `f` on a complex
Banach algebra `B`. -/
noncomputable def leftTranslate {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    (a : B) (f : StrongDual ℂ B) : StrongDual ℂ B :=
  f.comp (ContinuousLinearMap.mul ℂ B a)

/-- `f ∈ B*` is weakly almost periodic if `{L_a f | ‖a‖ ≤ 1}` is relatively weakly compact. -/
def IsWAP {B : Type} [NormedRing B] [NormedAlgebra ℂ B] (f : StrongDual ℂ B) : Prop :=
  IsCompact (closure ((toWeakSpace ℂ (StrongDual ℂ B)) ''
    {g : StrongDual ℂ B | ∃ a : B, ‖a‖ ≤ 1 ∧ g = leftTranslate a f}))

/-- `f ∈ A*` is weakly almost periodic on a (not necessarily unital) subalgebra `A ⊆ B` if
`{L_a f | a ∈ A, ‖a‖ ≤ 1}` is relatively weakly compact in `A*`. -/
def IsWAPOn {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    (A : NonUnitalSubalgebra ℂ B) (f : StrongDual ℂ A) : Prop :=
  IsCompact (closure ((toWeakSpace ℂ (StrongDual ℂ A)) ''
    {g : StrongDual ℂ A | ∃ a : A, ‖(a : B)‖ ≤ 1 ∧ ∀ x : A, g x = f (a * x)}))

/-- `B` is a small extension of a (not necessarily unital) subalgebra `A` if every Hahn–Banach
(norm-preserving) extension of a WAP functional on `A` is WAP on `B`. -/
def SmallExtension {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    (A : NonUnitalSubalgebra ℂ B) : Prop :=
  ∀ (f : StrongDual ℂ A), IsWAPOn A f →
    ∀ (g : StrongDual ℂ B), (∀ x : A, g x = f x) →
      (∀ c : ℝ, 0 ≤ c → (∀ x : A, ‖f x‖ ≤ c * ‖(x : B)‖) → ‖g‖ ≤ c) → IsWAP g

/-- A complex Banach space `E` is reflexive if the canonical evaluation map `E → E**` is
surjective. -/
def IsReflexive (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ E)

/-- Convolution product on `ℓ¹(S)` for a semigroup `S`. -/
noncomputable def conv {S : Type} [Semigroup S]
    (a b : lp (fun _ : S => ℂ) 1) (t : S) : ℂ :=
  by
    classical
    exact ∑' p : S × S, if p.1 * p.2 = t then a p.1 * b p.2 else 0

/-- Weak*-to-WOT continuity condition: for every `x ∈ E` and `φ ∈ E*`, the functional
`a ↦ φ (π a x)` is represented by a `c₀(S)` function. -/
def WeakStarToWOT {S E : Type} [Semigroup S] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (π : lp (fun _ : S => ℂ) 1 → (E →L[ℂ] E)) : Prop :=
  ∀ (x : E) (φ : StrongDual ℂ E),
    ∃ c : S → ℂ, Tendsto c cofinite (𝓝 0) ∧
      ∀ a : lp (fun _ : S => ℂ) 1, φ (π a x) = ∑' s : S, a s * c s

/-- Question 2 of MathOverflow 443705 (affirmative existence reading). -/
theorem main :
    ∃ (S : Type) (_ : Semigroup S) (_ : IsCancelMul S) (_ : Infinite S)
      (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
      (π : lp (fun _ : S => ℂ) 1 → (E →L[ℂ] E)),
      IsReflexive E ∧
      (∀ a : lp (fun _ : S => ℂ) 1, ‖π a‖ = ‖a‖) ∧
      (∀ a b : lp (fun _ : S => ℂ) 1,
        π (a + b) = π a + π b ∧ ∀ z : ℂ, π (z • a) = z • π a) ∧
      (∀ (a b c : lp (fun _ : S => ℂ) 1), (∀ t, c t = conv a b t) → π c = π a * π b) ∧
      WeakStarToWOT π ∧
      ∃ A : NonUnitalSubalgebra ℂ (E →L[ℂ] E),
        (A : Set (E →L[ℂ] E)) = Set.range π ∧ SmallExtension A := by
  sorry

end OMA.S_mo_443705
