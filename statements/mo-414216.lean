import Mathlib

/-!
# Finite unions of polynomial and recurrence families for H = 13 Diophantine equations

Source: https://mathoverflow.net/questions/414216

Following MO 414216 (Bogdan Grechuk), an integer Diophantine equation `P(x₁, …, xₙ) = 0` is
considered solved if its integer solution set `S ⊆ ℤⁿ` can be expressed as a finite union
`S = S₁ ∪ … ∪ Sₘ`, where each `Sᵢ` is either a polynomial family or a family defined by
recurrence relations.

A set `S ⊆ ℤⁿ` is a polynomial family if there exist integer polynomials `P₁, …, Pₙ` in
`k` variables `u₁, …, uₖ` such that `x ∈ S` if and only if there exists `u ∈ ℤᵏ` with
`xᵢ = Pᵢ(u)` for all `i`.

For recurrence relations (not given a formal definition in MO 414216 itself; see the linked
question MO 410297, which illustrates Pell's equation `x² - 2y² = 1`), we formalize a family
defined by recurrence relations as the image of integer parameters `u ∈ ℤᵏ` and nonnegative
step counts `t ∈ ℕʳ` under a polynomial map `Q` in `(u, a(u, t))`, where `a(u, t) ∈ ℤᵈ` is
obtained from an initial vector `a₀(u)` (polynomial in `u`) by applying pairwise commuting
transition matrices `M₁(u), …, Mᵣ(u)` (polynomial in `u`) `t₁, …, tᵣ` times respectively.
This has no Diophantine side condition (every fixed `t ∈ ℕʳ` gives a polynomial family in `u`
contained in `S`), while faithfully covering constant-coefficient linear recurrences of any
order and affine shift (via companion matrices and an extra coordinate equal to `1`),
two-sided recurrences for matrices in `GL_d(ℤ)` (via finite unions over sign branches of
exponents), higher-rank unit groups of norm-form equations (`r ≥ 2`), and parametric Pell /
Chebyshev families (transition matrices polynomial in `u`). Note that `r = 0, d = 0` already
recovers polynomial families; both predicates are kept separate in `IsSolved` to mirror the
question verbatim.

Using size `H` (substitute `2` for every variable, replace every coefficient by its absolute
value, and evaluate), the post lists all remaining `H = 13` equations (nine equations across
six displayed lines):
* `x³ + 1 = yz`
* `x²y = z² + 1` and `x²y = z² - 1`
* `x²y = tz + 1`
* `x² + y² + 1 = zt` and `x² + y² - 1 = zt`
* `x² + 1 = yzt` and `x² - 1 = yzt`
* `x₁x₂x₃ + x₄x₅ = 1`

`main` states that each of these nine integer solution sets is a finite union of polynomial
families and/or recurrence families (matching the accepted answer on the source page, which
reports polynomial parametrizations for all nine).
-/

namespace OMA.S_mo_414216

/-- A subset `S ⊆ ℤⁿ` is a polynomial family if it is the exact image of `ℤᵏ` under an `n`-tuple
of integer polynomials in `k` variables. -/
def IsPolyFamily {n : ℕ} (S : Set (Fin n → ℤ)) : Prop :=
  ∃ (k : ℕ) (P : Fin n → MvPolynomial (Fin k) ℤ),
    S = {x | ∃ u : Fin k → ℤ, ∀ i, x i = MvPolynomial.eval u (P i)}

/-- Apply integer transition matrices `M 0, …, M (r - 1)` respectively `t 0, …, t (r - 1)`
times to a vector `v ∈ ℤᵈ`. -/
def applyRec {d : ℕ} :
    ∀ {r : ℕ}, (Fin r → Matrix (Fin d) (Fin d) ℤ) → (Fin r → ℕ) →
      (Fin d → ℤ) → (Fin d → ℤ)
  | 0, _, _, v => v
  | _ + 1, M, t, v =>
      (M 0 ^ t 0).mulVec (applyRec (fun i => M i.succ) (fun i => t i.succ) v)

/-- A subset `S ⊆ ℤⁿ` is a recurrence family if it is parametrized without side conditions by
integer parameters `u ∈ ℤᵏ` and nonnegative step counts `t ∈ ℕʳ` through integer polynomials in
`u` and the state `a(u, t) = (∏ Mⱼ(u)^{tⱼ}) a₀(u)` of a multi-index system of pairwise commuting
linear recurrences whose transition matrices and initial vector depend polynomially on `u`. -/
def IsRecurrenceFamily {n : ℕ} (S : Set (Fin n → ℤ)) : Prop :=
  ∃ (k r d : ℕ)
    (M : Fin r → Matrix (Fin d) (Fin d) (MvPolynomial (Fin k) ℤ))
    (a₀ : Fin d → MvPolynomial (Fin k) ℤ)
    (Q : Fin n → MvPolynomial (Fin k ⊕ Fin d) ℤ),
    (∀ i j, Commute (M i) (M j)) ∧
    S = {x | ∃ (u : Fin k → ℤ) (t : Fin r → ℕ),
      ∀ l, x l = MvPolynomial.eval
        (Sum.elim u (applyRec (fun j => (MvPolynomial.eval u).mapMatrix (M j)) t
          (fun i => MvPolynomial.eval u (a₀ i)))) (Q l)}

/-- A subset `S ⊆ ℤⁿ` is solved in the sense of MO 414216 if it is a finite union of polynomial
families and/or recurrence families. -/
def IsSolved {n : ℕ} (S : Set (Fin n → ℤ)) : Prop :=
  ∃ (m : ℕ) (F : Fin m → Set (Fin n → ℤ)),
    S = ⋃ i, F i ∧ ∀ i, IsPolyFamily (F i) ∨ IsRecurrenceFamily (F i)

/-- Integer solution set of `x³ + 1 = yz`. -/
def solEq1 : Set (Fin 3 → ℤ) :=
  {v | v 0 ^ 3 + 1 = v 1 * v 2}

/-- Integer solution set of `x²y = z² + 1`. -/
def solEq2 : Set (Fin 3 → ℤ) :=
  {v | v 0 ^ 2 * v 1 = v 2 ^ 2 + 1}

/-- Integer solution set of `x²y = z² - 1`. -/
def solEq3 : Set (Fin 3 → ℤ) :=
  {v | v 0 ^ 2 * v 1 = v 2 ^ 2 - 1}

/-- Integer solution set of `x²y = tz + 1`. -/
def solEq4 : Set (Fin 4 → ℤ) :=
  {v | v 0 ^ 2 * v 1 = v 3 * v 2 + 1}

/-- Integer solution set of `x² + y² + 1 = zt`. -/
def solEq5 : Set (Fin 4 → ℤ) :=
  {v | v 0 ^ 2 + v 1 ^ 2 + 1 = v 2 * v 3}

/-- Integer solution set of `x² + y² - 1 = zt`. -/
def solEq6 : Set (Fin 4 → ℤ) :=
  {v | v 0 ^ 2 + v 1 ^ 2 - 1 = v 2 * v 3}

/-- Integer solution set of `x² + 1 = yzt`. -/
def solEq7 : Set (Fin 4 → ℤ) :=
  {v | v 0 ^ 2 + 1 = v 1 * v 2 * v 3}

/-- Integer solution set of `x² - 1 = yzt`. -/
def solEq8 : Set (Fin 4 → ℤ) :=
  {v | v 0 ^ 2 - 1 = v 1 * v 2 * v 3}

/-- Integer solution set of `x₁x₂x₃ + x₄x₅ = 1`. -/
def solEq9 : Set (Fin 5 → ℤ) :=
  {v | v 0 * v 1 * v 2 + v 3 * v 4 = 1}

/-- Each of the nine `H = 13` Diophantine equations listed in MO 414216 has an integer solution
set expressible as a finite union of polynomial families and/or recurrence families. -/
theorem main :
    IsSolved solEq1 ∧
    IsSolved solEq2 ∧
    IsSolved solEq3 ∧
    IsSolved solEq4 ∧
    IsSolved solEq5 ∧
    IsSolved solEq6 ∧
    IsSolved solEq7 ∧
    IsSolved solEq8 ∧
    IsSolved solEq9 := by
  sorry

end OMA.S_mo_414216
