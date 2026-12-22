import Mathlib

/-!
# Nonnegativity of Fomin–Gelfand–Postnikov commuting difference operators on quantum Schubert polynomials

Source: https://mathoverflow.net/questions/471198

For `n : ℕ`, we work in `MvPolynomial (Fin n ⊕ Fin (n - 1)) ℤ`, where:
* `Sum.inl k` represents `x_{k+1}` (`1 ≤ k + 1 ≤ n`),
* `Sum.inr t` represents `q_{t+1}` (`1 ≤ t + 1 ≤ n - 1`).

The adjacent transposition `s_{i+1}` (`i : Fin (n - 1)`) acts on the `x`-variables via the
divided difference operator `∂_{i+1}(f) = (f - s_{i+1} f) / (x_{i+1} - x_{i+2})`, defined
computably on monomials (leaving the `q`-variables fixed). For any permutation `v ∈ S_n` and
reduced word `l` of `v`, `∂^v = ∂_{l₁} ⋯ ∂_{l_m}` (independent of the choice of reduced word
by the nil-Hecke relations).

For `i < j`, `q_{ij} = ∏_{t=i}^{j-1} q_t` (0-based indices) and `t_{ij} = (i j)` has the
explicit reduced word `[i, i+1, …, j-1, j-2, …, i]`. The commuting Fomin–Gelfand–Postnikov
difference operators are
`χ_k = x_k - ∑_{i < k} q_{ik} ∂^{t_{ik}} + ∑_{k < j} q_{kj} ∂^{t_{kj}}`.

Evaluating a polynomial `P(x, q) ∈ ℤ[x₁, …, x_n, q₁, …, q_{n-1}]` at `(χ₁, …, χ_n)` (with `q_t`
acting by left multiplication and `x_k` acting by `χ_k`) defines an operator `evalChi n P`.
The quantum Schubert polynomial `S_u^q(x, q)` is uniquely characterized by the condition that
its "constant term" `(evalChi n S_u^q) 1` equals the ordinary single Schubert polynomial
`S_u(x) = ∂_{u⁻¹ w₀} (∏_{i+j ≤ n} x_i)`.

`main` states that for every `n : ℕ`, every `u ∈ S_n`, and any reduced words for `u⁻¹ w₀`
and for all `v ∈ S_n`, there exists a unique quantum Schubert polynomial `S_u^q` with
`(evalChi n S_u^q) 1 = S_u(x)`, and a unique expansion
`evalChi n S_u^q = ∑_{v ∈ S_n} p_{uv}(x, q) ∂^v` with `p_{uv} ∈ ℤ[x, q]`, and every
coefficient of every `p_{uv}(x, q)` is nonnegative.

The accepted answer (answer id 516390) proves this via the identity
`p_{uv}(x, q) = ∑_d c_{v, u}^{1, d}(x; 0) q^d` and the positivity of triple quantum Schubert
structure constants (`arXiv:2610.31533`).
-/

namespace OMA.S_mo_471198

/-- Variables `(x₁, …, x_n, q₁, …, q_{n-1})`. -/
abbrev Var (n : ℕ) := Fin n ⊕ Fin (n - 1)

/-- Left index `i : Fin n` embedded as `⟨i.val, _⟩`. -/
def leftIdx {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, by omega⟩

/-- Right index `i + 1 : Fin n` embedded as `⟨i.val + 1, _⟩`. -/
def rightIdx {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by omega⟩

/-- Adjacent transposition `s_{i+1} ∈ S_n`. -/
def adjSwap (n : ℕ) (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap (leftIdx i) (rightIdx i)

/-- Reversal permutation `w₀ ∈ S_n`. -/
def revPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  Fin.revPerm

/-- Coxeter length (number of inversions) of a permutation `v ∈ S_n`. -/
def invLength {n : ℕ} (v : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ v p.2 < v p.1).card

/-- `l` is a reduced word for `v ∈ S_n` if its product equals `v` and its length equals `ℓ(v)`. -/
def IsReducedWord (n : ℕ) (l : List (Fin (n - 1))) (v : Equiv.Perm (Fin n)) : Prop :=
  l.length = invLength v ∧ l.foldr (fun i acc => adjSwap n i * acc) 1 = v

/-- Divided difference `∂_{i+1}` evaluated on a single monomial `x^m`. -/
noncomputable def divDiffMono (n : ℕ) (i : Fin (n - 1)) (m : Var n →₀ ℕ) :
    MvPolynomial (Var n) ℤ :=
  let xi : Var n := Sum.inl (leftIdx i)
  let xj : Var n := Sum.inl (rightIdx i)
  let a := m xi
  let b := m xj
  let base : Var n →₀ ℕ := m.erase xi |>.erase xj
  if a = b then 0
  else if b < a then
    ∑ k ∈ Finset.range (a - b),
      MvPolynomial.monomial
        (base + Finsupp.single xi (b + k) + Finsupp.single xj (a - 1 - k)) 1
  else
    - ∑ k ∈ Finset.range (b - a),
      MvPolynomial.monomial
        (base + Finsupp.single xi (a + k) + Finsupp.single xj (b - 1 - k)) 1

/-- Divided difference operator `∂_{i+1}(f) = (f - s_{i+1} f) / (x_{i+1} - x_{i+2})`,
acting only on the `x`-variables. -/
noncomputable def divDiff (n : ℕ) (i : Fin (n - 1)) (f : MvPolynomial (Var n) ℤ) :
    MvPolynomial (Var n) ℤ :=
  ∑ m ∈ f.support, MvPolynomial.coeff m f • divDiffMono n i m

/-- Composition `∂_{l₁} ∘ ⋯ ∘ ∂_{l_m}` of divided difference operators along a word `l`. -/
noncomputable def divDiffList (n : ℕ) (l : List (Fin (n - 1))) (f : MvPolynomial (Var n) ℤ) :
    MvPolynomial (Var n) ℤ :=
  l.foldr (divDiff n) f

/-- Explicit reduced word `[i, i+1, …, j-1, j-2, …, i]` for the transposition `t_{ij}` (`i < j`). -/
def transpWord (n : ℕ) (i j : Fin n) (_h : i.val < j.val) : List (Fin (n - 1)) :=
  (List.range (j.val - i.val)).pmap
    (fun d hd => ⟨i.val + d, by omega⟩)
    (fun d hd => by rw [List.mem_range] at hd; omega) ++
  (List.range (j.val - i.val - 1)).reverse.pmap
    (fun d hd => ⟨i.val + d, by omega⟩)
    (fun d hd => by rw [List.mem_reverse, List.mem_range] at hd; omega)

/-- Quantum monomial `q_{ij} = ∏_{i ≤ t < j} q_t` (0-based indices). -/
noncomputable def qMon (n : ℕ) (i j : Fin n) : MvPolynomial (Var n) ℤ :=
  ∏ t ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun t => i.val ≤ t.val ∧ t.val < j.val),
    MvPolynomial.X (Sum.inr t)

/-- The `k`-th Fomin–Gelfand–Postnikov commuting difference operator:
`χ_k = x_k - ∑_{i < k} q_{ik} ∂^{t_{ik}} + ∑_{k < j} q_{kj} ∂^{t_{kj}}`. -/
noncomputable def applyChi (n : ℕ) (k : Fin n) (f : MvPolynomial (Var n) ℤ) :
    MvPolynomial (Var n) ℤ :=
  MvPolynomial.X (Sum.inl k) * f
    - ∑ i : Fin n,
        if h : i.val < k.val then qMon n i k * divDiffList n (transpWord n i k h) f else 0
    + ∑ j : Fin n,
        if h : k.val < j.val then qMon n k j * divDiffList n (transpWord n k j h) f else 0

/-- Apply a single monomial `q^{m_q} x^{m_x}` evaluated at `(χ₁, …, χ_n)` to `f`. -/
noncomputable def applyChiMon (n : ℕ) (m : Var n →₀ ℕ) (f : MvPolynomial (Var n) ℤ) :
    MvPolynomial (Var n) ℤ :=
  let qPart : MvPolynomial (Var n) ℤ :=
    ∏ t : Fin (n - 1), MvPolynomial.X (Sum.inr t) ^ m (Sum.inr t)
  qPart * (List.finRange n).foldr (fun k acc => (applyChi n k)^[m (Sum.inl k)] acc) f

/-- Evaluate `P(x, q) ∈ ℤ[x, q]` at `(χ₁, …, χ_n)` (leaving `q`-variables acting by
multiplication) as an operator on `MvPolynomial (Var n) ℤ`. -/
noncomputable def evalChi (n : ℕ) (P f : MvPolynomial (Var n) ℤ) : MvPolynomial (Var n) ℤ :=
  ∑ m ∈ P.support, MvPolynomial.coeff m P • applyChiMon n m f

/-- Top single Schubert polynomial `S_{w₀}(x) = ∏_{i+j ≤ n} x_i` (1-based `i, j`). -/
noncomputable def singleSchubertTop (n : ℕ) : MvPolynomial (Var n) ℤ :=
  ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val + p.2.val + 1 < n),
    MvPolynomial.X (Sum.inl p.1)

/-- Ordinary single Schubert polynomial `S_u(x) = ∂_l S_{w₀}(x)` for a reduced word `l` of `u⁻¹ w₀`. -/
noncomputable def singleSchubert (n : ℕ) (l : List (Fin (n - 1))) : MvPolynomial (Var n) ℤ :=
  divDiffList n l (singleSchubertTop n)

theorem main :
    ∀ (n : ℕ) (u : Equiv.Perm (Fin n))
      (lu : List (Fin (n - 1)))
      (lv : Equiv.Perm (Fin n) → List (Fin (n - 1))),
      IsReducedWord n lu (u⁻¹ * revPerm n) →
      (∀ v, IsReducedWord n (lv v) v) →
      ∃ (S_q : MvPolynomial (Var n) ℤ)
        (p : Equiv.Perm (Fin n) → MvPolynomial (Var n) ℤ),
        evalChi n S_q 1 = singleSchubert n lu ∧
        (∀ f, evalChi n S_q f = ∑ v, p v * divDiffList n (lv v) f) ∧
        (∀ S_q', evalChi n S_q' 1 = singleSchubert n lu → S_q' = S_q) ∧
        (∀ q : Equiv.Perm (Fin n) → MvPolynomial (Var n) ℤ,
          (∀ f, evalChi n S_q f = ∑ v, q v * divDiffList n (lv v) f) →
          q = p) ∧
        ∀ v m, 0 ≤ MvPolynomial.coeff m (p v) := by
  sorry

end OMA.S_mo_471198
