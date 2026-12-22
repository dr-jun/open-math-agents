import Mathlib

/-!
# Positivity of Schubert–Schur products

Source: https://mathoverflow.net/questions/489507

Let `u ∈ S_n` be a permutation with last descent at `m` (1-based), `k > 0`, and `λ` a partition
with at most `k` parts (`λ₀ ≥ λ₁ ≥ ⋯ ≥ λ_{k-1}`). Let `s_λ(x₁, …, x_k)` be the Schur polynomial
in the first `k` variables (defined as the generating polynomial of semistandard Young tableaux
of shape `λ` with entries in `{1, …, k}`) and `𝔖_u(x₁, …, x_n)` the Schubert polynomial of `u`
(defined via divided difference operators `∂_i(f) = (f - s_i f) / (x_i - x_{i+1})` starting from
`𝔖_{w₀} = x₁^{n-1} x₂^{n-2} ⋯ x_{n-1}`).

We state both:
1. Schubert-positivity of `s_λ(x₁, …, x_k) * 𝔖_u(x₁, …, x_n)` (the general Schubert–Schur
   positivity result referenced in the accepted answer, answer id 516848, Theorem 1.5 of
   arXiv:2611.10953), and
2. Schubert-positivity of `e_k^p * s_λ(x₁, …, x_k) * 𝔖_u(x₁, …, x_n)` with the explicit shift
   `p = N - k`, where `e_k = x₁ ⋯ x_k` and `N = max {code_i(u) + i - 1 : i > k, code_i(u) ≠ 0}`
   (written 0-based as `code_{i₀}(u) + i₀` for `k ≤ i₀ < n` with `code_{i₀}(u) ≠ 0`).

(In fact (2) follows from (1) by shifting every part of `λ` upward by `p`, since
`e_k^p * s_λ = s_{λ + p^k}`.)
-/

namespace OMA.S_mo_489507

/-- Left index `i : Fin n` embedded from `i : Fin (n - 1)`. -/
def leftIdx {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, by omega⟩

/-- Right index `i + 1 : Fin n` embedded from `i : Fin (n - 1)`. -/
def rightIdx {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by omega⟩

/-- Adjacent transposition `s_{i+1} ∈ S_n`. -/
def adjSwap (n : ℕ) (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap (leftIdx i) (rightIdx i)

/-- Reversal permutation `w₀ ∈ S_n`. -/
def revPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  Fin.revPerm

/-- Coxeter length (number of inversions) of `v ∈ S_n`. -/
def invLength {n : ℕ} (v : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ v p.2 < v p.1).card

/-- `l` is a reduced word for `v ∈ S_n`. -/
def IsReducedWord (n : ℕ) (l : List (Fin (n - 1))) (v : Equiv.Perm (Fin n)) : Prop :=
  l.length = invLength v ∧ l.foldr (fun i acc => adjSwap n i * acc) 1 = v

/-- Lehmer code entry `code_i(u) = #{j > i | u j < u i}` (0-based). -/
def lehmerCode {n : ℕ} (u : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ u j < u i).card

/-- Divided difference `∂_{i+1}` evaluated on a single monomial `x^m`. -/
noncomputable def divDiffMono (n : ℕ) (i : Fin (n - 1)) (m : Fin n →₀ ℕ) :
    MvPolynomial (Fin n) ℤ :=
  let xi : Fin n := leftIdx i
  let xj : Fin n := rightIdx i
  let a := m xi
  let b := m xj
  let base : Fin n →₀ ℕ := m.erase xi |>.erase xj
  if a = b then 0
  else if b < a then
    ∑ t ∈ Finset.range (a - b),
      MvPolynomial.monomial
        (base + Finsupp.single xi (b + t) + Finsupp.single xj (a - 1 - t)) 1
  else
    - ∑ t ∈ Finset.range (b - a),
      MvPolynomial.monomial
        (base + Finsupp.single xi (a + t) + Finsupp.single xj (b - 1 - t)) 1

/-- Divided difference operator `∂_{i+1}(f) = (f - s_{i+1} f) / (x_{i+1} - x_{i+2})`. -/
noncomputable def divDiff (n : ℕ) (i : Fin (n - 1)) (f : MvPolynomial (Fin n) ℤ) :
    MvPolynomial (Fin n) ℤ :=
  ∑ m ∈ f.support, MvPolynomial.coeff m f • divDiffMono n i m

/-- Top Schubert polynomial `𝔖_{w₀}(x₁, …, x_n) = ∏_{i=1}^n x_i^{n - i}`. -/
noncomputable def schubertTop (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ i : Fin n, MvPolynomial.X i ^ (n - 1 - i.val)

/-- Schubert polynomial `𝔖_w = ∂_l 𝔖_{w₀}` for a reduced word `l` of `w⁻¹ w₀`. -/
noncomputable def schubertPoly (n : ℕ) (l : List (Fin (n - 1))) : MvPolynomial (Fin n) ℤ :=
  l.foldr (divDiff n) (schubertTop n)

/-- A semistandard Young tableau of shape `lam : Fin k → ℕ` with entries in `Fin k`. -/
def IsSSYT {k : ℕ} (lam : Fin k → ℕ) (T : (i : Fin k) → Fin (lam i) → Fin k) : Prop :=
  (∀ i j₁ j₂, j₁ ≤ j₂ → T i j₁ ≤ T i j₂) ∧
  (∀ (i₁ i₂ : Fin k) (j : ℕ) (h₁ : j < lam i₁) (h₂ : j < lam i₂),
    i₁ < i₂ → T i₁ ⟨j, h₁⟩ < T i₂ ⟨j, h₂⟩)

/-- Schur polynomial `s_λ(x₁, …, x_k)` embedded into `ℤ[x₁, …, x_M]`. -/
noncomputable def schurPoly (M k : ℕ) (hk : k ≤ M) (lam : Fin k → ℕ) :
    MvPolynomial (Fin M) ℤ := by
  classical
  exact ∑ T : {T : (i : Fin k) → Fin (lam i) → Fin k // IsSSYT lam T},
    ∏ i : Fin k, ∏ j : Fin (lam i), MvPolynomial.X ⟨(T.val i j).val, by omega⟩

/-- The `k`-th elementary symmetric polynomial `e_k(x₁, …, x_k) = x₁ ⋯ x_k` in `ℤ[x₁, …, x_M]`. -/
noncomputable def elemProd (M k : ℕ) (hk : k ≤ M) : MvPolynomial (Fin M) ℤ :=
  ∏ i : Fin k, MvPolynomial.X ⟨i.val, by omega⟩

/-- The shift `p = N - k` from the question, where `N = max {code_{i₀}(u) + i₀ | k ≤ i₀, code_{i₀}(u) ≠ 0}`. -/
def shiftP {n : ℕ} (k : ℕ) (u : Equiv.Perm (Fin n)) : ℕ :=
  let S := ((Finset.univ : Finset (Fin n)).filter fun i => k ≤ i.val ∧ 0 < lehmerCode u i).image
    fun i => lehmerCode u i + i.val
  S.sup id - k

/-- Schubert–Schur positivity: for every `u ∈ S_n`, `k > 0`, and partition `λ` of at most `k`
parts, `s_λ(x₁, …, x_k) * 𝔖_u` (and hence `e_k^{shiftP k u} * s_λ(x₁, …, x_k) * 𝔖_u`) is a
nonnegative integer linear combination of Schubert polynomials `𝔖_w`. -/
theorem main :
    ∀ (n k : ℕ) (u : Equiv.Perm (Fin n)) (lu : List (Fin (n - 1))) (lam : Fin k → ℕ),
      0 < k →
      Antitone lam →
      IsReducedWord n lu (u⁻¹ * revPerm n) →
      ∃ (M : ℕ) (hn : n ≤ M) (hk : k ≤ M),
        ∀ (lw : Equiv.Perm (Fin M) → List (Fin (M - 1))),
          (∀ w, IsReducedWord M (lw w) (w⁻¹ * revPerm M)) →
          (∃ c : Equiv.Perm (Fin M) → ℕ,
            schurPoly M k hk lam *
              MvPolynomial.rename (Fin.castLE hn) (schubertPoly n lu) =
              ∑ w, (c w : MvPolynomial (Fin M) ℤ) * schubertPoly M (lw w)) ∧
          (∃ c : Equiv.Perm (Fin M) → ℕ,
            elemProd M k hk ^ shiftP k u * schurPoly M k hk lam *
              MvPolynomial.rename (Fin.castLE hn) (schubertPoly n lu) =
              ∑ w, (c w : MvPolynomial (Fin M) ℤ) * schubertPoly M (lw w)) := by
  sorry

end OMA.S_mo_489507
