import Mathlib

/-!
# Positivity of β-double Grothendieck polynomials in double Schubert polynomials

Source: https://mathoverflow.net/questions/514650

For `n : ℕ`, we work in `MvPolynomial (Fin n ⊕ (Fin n ⊕ Unit)) ℤ`, where:
* `Sum.inl i` represents `x_{i+1}`,
* `Sum.inr (Sum.inl j)` represents `y_{j+1}`,
* `Sum.inr (Sum.inr ())` represents `β`.

The adjacent transposition `s_{i+1}` (`i : Fin (n - 1)`) acts on the `x`-variables via the
divided difference operator `∂_{i+1}(f) = (f - s_{i+1} f) / (x_{i+1} - x_{i+2})`, defined
computably on monomials using the exact identity `(x^a y^b - x^b y^a) / (x - y)`.
The `β`-isobaric divided difference operator is `π_{i+1}^{(β)}(f) = ∂_{i+1}((1 + β x_{i+2}) f)`.

Let `w₀` be the reversal permutation of `Fin n`. Starting from
`G_{w₀}^{(β)}(x; y) = ∏_{i+j ≤ n} (x_i + y_j + β x_i y_j)` (with 1-based indices `i, j`, i.e.,
`i.val + j.val + 1 < n` in 0-based `Fin n`), for any reduced word `v₁ ⋯ v_m` of `u⁻¹ w₀`
we set `G_u^{(β)}(x; y) = π_{v₁}^{(β)} ⋯ π_{v_m}^{(β)} G_{w₀}^{(β)}(x; y)`.
The double Schubert polynomial is `S_w(x; y) = G_w^{(0)}(x; -y)`, obtained by applying the
ordinary divided differences `∂_{v₁} ⋯ ∂_{v_m}` along a reduced word of `w⁻¹ w₀` to
`∏_{i+j ≤ n} (x_i - y_j)`.

`main` states that for every `n : ℕ`, every `u ∈ S_n`, and any choices of reduced words
for `u⁻¹ w₀` and for `w⁻¹ w₀` (`w ∈ S_n`), there exists a unique family of polynomials
`p_u^w(y, β) ∈ ℤ[y₁, …, y_n, β]` such that `G_u^{(β)}(x; y) = ∑ w, p_u^w(y, β) S_w(x; y)`,
and every coefficient of every `p_u^w(y, β)` is nonnegative.

The accepted answer (answer id 515862) proves this theorem by combining the Fomin–Kirillov
Cauchy formula for `β`-double Grothendieck polynomials, Lenart's theorem (the `y = 0` case),
and the Fomin–Kirillov Cauchy formula for double Schubert polynomials.
-/

namespace OMA.S_mo_514650

/-- Variables `(x₁, …, x_n, y₁, …, y_n, β)`. -/
abbrev Var (n : ℕ) := Fin n ⊕ (Fin n ⊕ Unit)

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

/-- Isobaric divided difference operator `π_{i+1}^{(β)}(f) = ∂_{i+1}((1 + β x_{i+2}) f)`. -/
noncomputable def piOp (n : ℕ) (i : Fin (n - 1)) (f : MvPolynomial (Var n) ℤ) :
    MvPolynomial (Var n) ℤ :=
  divDiff n i ((1 + MvPolynomial.X (Sum.inr (Sum.inr ())) *
    MvPolynomial.X (Sum.inl (rightIdx i))) * f)

/-- Top `β`-double Grothendieck polynomial `G_{w₀}^{(β)}(x; y) = ∏_{i+j ≤ n} (x_i + y_j + β x_i y_j)`. -/
noncomputable def betaGrothTop (n : ℕ) : MvPolynomial (Var n) ℤ :=
  ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val + p.2.val + 1 < n),
    let xi : MvPolynomial (Var n) ℤ := MvPolynomial.X (Sum.inl p.1)
    let yj : MvPolynomial (Var n) ℤ := MvPolynomial.X (Sum.inr (Sum.inl p.2))
    let beta : MvPolynomial (Var n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr ()))
    xi + yj + beta * xi * yj

/-- `β`-double Grothendieck polynomial `G_u^{(β)}(x; y) = π_{l}^{(β)} G_{w₀}^{(β)}(x; y)`
for a reduced word `l` of `u⁻¹ w₀`. -/
noncomputable def betaGroth (n : ℕ) (l : List (Fin (n - 1))) : MvPolynomial (Var n) ℤ :=
  l.foldr (piOp n) (betaGrothTop n)

/-- Top double Schubert polynomial `S_{w₀}(x; y) = ∏_{i+j ≤ n} (x_i - y_j)`. -/
noncomputable def doubleSchubertTop (n : ℕ) : MvPolynomial (Var n) ℤ :=
  ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val + p.2.val + 1 < n),
    (MvPolynomial.X (Sum.inl p.1) - MvPolynomial.X (Sum.inr (Sum.inl p.2)))

/-- Double Schubert polynomial `S_w(x; y) = ∂_l S_{w₀}(x; y) = G_w^{(0)}(x; -y)`
for a reduced word `l` of `w⁻¹ w₀`. -/
noncomputable def doubleSchubert (n : ℕ) (l : List (Fin (n - 1))) : MvPolynomial (Var n) ℤ :=
  l.foldr (divDiff n) (doubleSchubertTop n)

theorem main :
    ∀ (n : ℕ) (u : Equiv.Perm (Fin n))
      (lu : List (Fin (n - 1)))
      (lw : Equiv.Perm (Fin n) → List (Fin (n - 1))),
      IsReducedWord n lu (u⁻¹ * revPerm n) →
      (∀ w, IsReducedWord n (lw w) (w⁻¹ * revPerm n)) →
      ∃ p : Equiv.Perm (Fin n) → MvPolynomial (Fin n ⊕ Unit) ℤ,
        betaGroth n lu =
          ∑ w, MvPolynomial.rename Sum.inr (p w) * doubleSchubert n (lw w) ∧
        (∀ q : Equiv.Perm (Fin n) → MvPolynomial (Fin n ⊕ Unit) ℤ,
          betaGroth n lu =
            ∑ w, MvPolynomial.rename Sum.inr (q w) * doubleSchubert n (lw w) →
          q = p) ∧
        ∀ w m, 0 ≤ MvPolynomial.coeff m (p w) := by
  sorry

end OMA.S_mo_514650
