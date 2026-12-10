import Mathlib

/-!
# Singular Transcritical Bogdanov-Takens (stBT) Unfolding in the Kuznetsov-Osojnik Tumour-Immune Model

Complete zero-sorry Lean 4.33.1 formalisation of the distinguished-ray periodic-orbit selection
theorem for Section 6.2.1 of Lapuz and Wechselberger (arXiv:2609.26327v1, 2026):

1. **Exact Eq. (3) Coordinate Transformation & Slow-Manifold 2nd-Order Jet**:
   Proves the exact affine equivalence of the 3D Kuznetsov-Osojnik system (Eq. (3)) to `(p, v, w)`,
   the `O(b^3)` slow-manifold invariance residual of the quadratic Fenichel jet `w = b*w₁ + b^2*w₂`,
   and the exact leading Lotka-Volterra Hamiltonian flow plus first-order perturbation `(firstX, firstZ)`
   with explicit `O(b^4)` remainders.
2. **Exact Return-Energy Cycle Integral**:
   Proves `∫_0^T drift = (1/B - 1/g) J + (σ - σ₀) I` on every positive closed orbit of the leading
   Lotka-Volterra Hamiltonian system.
3. **Convex Lotka-Volterra Sublevel Geometry & 2D Brunn-Minkowski Log-Concavity (proved from scratch)**:
   Defines the convex energy `φ(t) = e^t - 1 - t`, its inverse branches `φNegInv ≤ 0 ≤ φPosInv`,
   the sublevel area `W(A, h)` and weighted area `I_area(A, h)`, and proves `ConcaveOn ℝ (Ici 0) (√ ∘ W A)`
   and `ConcaveOn ℝ (Ioi 0) (log ∘ W A)` directly by 1D quantile transport and Cauchy-Schwarz.
4. **Exact Exponential Convolution Identity & Monotonicity + Asymptotics of `R(A, h) = A W / I_area`**:
   Proves `I_area(A, h) = W(A, h) + (1/A) ∫_0^h e^(r/A) W(A, h-r) dr`, strict antitonicity of `R(A, ·)`
   on `(0, ∞)`, and the exact boundary limits `R(A, 0⁺) = A` and `R(A, ∞) = 0`.
5. **Main Periodic-Orbit Selection, Uniqueness, and Stability-Sign Theorem**:
   For `B ≠ g`, the first-order return-energy Melnikov function `ℳ(h) = (1/B - 1/g) (A W(A, h)) + (σ - σ₀) I_area(A, h)`
   admits a positive root `h_* > 0` if and only if `σ` lies strictly between `σ₀` and `σ_H := σ₀ - A (1/B - 1/g)`.
   Whenever it exists, `h_*` is unique, with slow-direction repelling sign (`B > g`: `ℳ < 0` on `(0, h_*)`,
   `ℳ > 0` on `(h_*, ∞)`) or attracting sign (`B < g`: `ℳ > 0` on `(0, h_*)`, `ℳ < 0` on `(h_*, ∞)`).
-/

open Set Filter MeasureTheory Topology

namespace TumorImmuneSTBT

/-! ## Section 1: Exact Eq. (3) Coordinate Equivalence and Slow-Manifold Jet -/

/-- The auxiliary parameter `ell(A, u, c, k) = -σ₀`. -/
noncomputable def ell (A u c k : ℝ) : ℝ :=
  A * u + c - k * (1 + 1 / A)

/-- First-order `x`-component `F(x, z)` of the reduced slow vector field. -/
def firstX (x z A u v c k : ℝ) : ℝ :=
  x * (u * (z - A) ^ 2 + v * x * (z - A) - c * (z - A) - k * x)

/-- First-order `z`-component `G(x, z)` of the reduced slow vector field. -/
def firstZ (x z A u v c k σ : ℝ) : ℝ :=
  (1 + A) * v * x * (z - A) - firstX x z A u v c k - A * σ

/-- Leading slow-manifold jet `w₁(p, v) = g^2 p v / (B + g)^2`. -/
noncomputable def w1Jet (B g p v : ℝ) : ℝ :=
  g ^ 2 * p * v / (B + g) ^ 2

/-- Second-order slow-manifold jet `w₂(p, v)`. -/
noncomputable def w2Jet (B g k p v : ℝ) : ℝ :=
  -g ^ 3 * p * v * ((B + g) * v + g * p) / (B + g) ^ 4 + k * B * g * w1Jet B g p v / (B + g)

/-- Slow-manifold quadratic graph `w = b*w₁ + b^2*w₂`. -/
noncomputable def wGraph (B g b k p v : ℝ) : ℝ :=
  b * w1Jet B g p v + b ^ 2 * w2Jet B g k p v

/-- Partial derivative `∂w/∂p` of the quadratic slow-manifold graph. -/
noncomputable def dwGraphDp (B g b k p v : ℝ) : ℝ :=
  b * (g ^ 2 * v / (B + g) ^ 2) +
    b ^ 2 * (-g ^ 3 * v * ((B + g) * v + 2 * g * p) / (B + g) ^ 4 + k * B * g ^ 3 * v / (B + g) ^ 3)

/-- Partial derivative `∂w/∂v` of the quadratic slow-manifold graph. -/
noncomputable def dwGraphDv (B g b k p v : ℝ) : ℝ :=
  b * (g ^ 2 * p / (B + g) ^ 2) +
    b ^ 2 * (-g ^ 3 * p * (2 * (B + g) * v + g * p) / (B + g) ^ 4 + k * B * g ^ 3 * p / (B + g) ^ 3)

/-- Reduced `p`-field `f_p(p, w)`. -/
noncomputable def fpField (B g b k p w : ℝ) : ℝ :=
  (k * b) * (-(B + g) * w - B * (k * b) * b * (g * p / (B + g) - w) ^ 2)

/-- Reduced `w`-field `f_w(p, v, w)`. -/
noncomputable def fwField (B g b k p v w : ℝ) : ℝ :=
  -(B + g) * w / g + b * (v - w) * (g * p / (B + g) - w) - B * fpField B g b k p w / (B + g)

/-- Denominator-cleared `v`-field `q * f_v(p, v, w)`. -/
noncomputable def qfvField (B g d b k α₂ γ₁ p v w σ : ℝ) : ℝ :=
  let S := B + g
  let ε := k * b
  let K := α₂ / d - γ₁
  let μ := -(1 + b * σ) * S * K / g ^ 2
  let X := g * p / S - w
  let Z := B * p / S + w
  let q := d + ε * b * X
  q * ε * (ε * μ - b * (v - w)) + ε ^ 2 * (α₂ - γ₁ * q) * Z - q * B * fpField B g b k p w / S

/-- Exact affine equivalence between Eq. (3) of Lapuz-Wechselberger and the desingularised `(p, v, w)` system. -/
theorem eq3_affine_equiv
    (B g d b k α₂ γ₁ p v w σ : ℝ)
    (hg : g ≠ 0) (hb : b ≠ 0) (hk : k ≠ 0)
    (hS : B + g ≠ 0)
    (hq : d + k * b * b * (g * p / (B + g) - w) ≠ 0) :
    let S := B + g
    let ε := k * b
    let K := α₂ / d - γ₁
    let μ := -(1 + b * σ) * S * K / g ^ 2
    let supply := b * (B / g + ε * μ)
    let X := g * p / S - w
    let Z := B * p / S + w
    let M := ε * b * X
    let C := ε * b * Z
    let E := ε * (B / g + b * (v - w))
    let q := d + M
    let binding := q * (E * M - ε * C)
    let Ct := binding
    let Mt := -binding + q * ε ^ 2 * (B * M * (1 - M) - g * C)
    let Et := -binding + q * (-ε ^ 2 * b * E + ε ^ 3 * supply) + ε ^ 3 * (α₂ - γ₁ * q) * C
    let pt := (Mt + Ct) / (ε * b)
    let wt := Ct / (ε * b) - B * pt / S
    let vt := Et / (ε * b) + wt
    let fp := fpField B g b k p w
    let fw := fwField B g b k p v w
    let fv := qfvField B g d b k α₂ γ₁ p v w σ / q
    pt = q * ε * fp ∧ wt = q * ε * fw ∧ vt = q * ε * fv := by
  intro S ε K μ supply X Z M C E q binding Ct Mt Et pt wt vt fp fw fv
  have hε : k * b ≠ 0 := mul_ne_zero hk hb
  have hε' : ε ≠ 0 := hε
  have hS' : S ≠ 0 := hS
  have hq' : q ≠ 0 := hq
  have hpt : pt = q * ε * fp := by
    dsimp only [pt, Mt, Ct, binding, fp, fpField, M, C, X, Z, ε, q, S]
    field_simp [hg, hb, hk, hS, hε, hq']
    ring
  have hwt : wt = q * ε * fw := by
    dsimp only [wt, fw, fwField]
    rw [hpt]
    dsimp only [Ct, binding, fp, fpField, M, C, E, X, Z, ε, q, S]
    field_simp [hg, hb, hk, hS, hε, hq']
    ring
  have hvt : vt = q * ε * fv := by
    have hqfv_eq : qfvField B g d b k α₂ γ₁ p v w σ =
        q * ε * (ε * μ - b * (v - w)) + ε ^ 2 * (α₂ - γ₁ * q) * Z - q * B * fp / S := by
      unfold qfvField
      rfl
    have h1 : vt = (Et + Ct) / (ε * b) - B * pt / S := by
      dsimp only [vt, wt]
      ring
    rw [h1, hpt]
    dsimp only [fv]
    rw [hqfv_eq]
    dsimp only [Et, Ct, supply, C, E]
    field_simp [hg, hb, hε', hS', hq']
    ring
  exact ⟨hpt, hwt, hvt⟩

/-- The quadratic slow-manifold jet `w = b*w₁ + b^2*w₂` satisfies the invariance equation through `O(b^2)`,
leaving an explicit `O(b^3)` residual. -/
theorem slow_manifold_invariance_order3
    (B g d b k α₂ γ₁ p v σ : ℝ)
    (hg : g ≠ 0) (hS : B + g ≠ 0) :
    let w := wGraph B g b k p v
    let q := d + k * b * b * (g * p / (B + g) - w)
    let invRes := q * (fwField B g b k p v w - dwGraphDp B g b k p v * fpField B g b k p w) -
      dwGraphDv B g b k p v * qfvField B g d b k α₂ γ₁ p v w σ
    ∃ R : ℝ, invRes = b ^ 3 * R := by
  intro w q invRes
  let S := B + g
  let w₁ := w1Jet B g p v
  let w₂ := w2Jet B g k p v
  let X₀ := g * p / S
  let X := X₀ - w
  let Z := B * p / S + w
  let K := α₂ / d - γ₁
  let μ := -(1 + b * σ) * S * K / g ^ 2
  let fp_div := k * (-S * (w₁ + b * w₂) - B * k * b * X ^ 2)
  let fw_div := -(v * w₂ + w₂ * X₀) + (w₁ + b * w₂) ^ 2 +
    B * k * (S * w₂ + B * k * X ^ 2) / S
  let qfv_div := q * k * (k * μ - (v - w)) +
    k ^ 2 * (α₂ - γ₁ * q) * Z - q * B * fp_div / S
  let dw_dp_div := (g ^ 2 * v / S ^ 2) +
    b * (-g ^ 3 * v * (S * v + 2 * g * p) / S ^ 4 + k * B * g ^ 3 * v / S ^ 3)
  let dw_dv_div := (g ^ 2 * p / S ^ 2) +
    b * (-g ^ 3 * p * (2 * S * v + g * p) / S ^ 4 + k * B * g ^ 3 * p / S ^ 3)
  have hfp : fpField B g b k p w = b ^ 2 * fp_div := by
    unfold fpField
    change (k * b) * (-S * (b * w₁ + b ^ 2 * w₂) - B * (k * b) * b * X ^ 2) = b ^ 2 * fp_div
    dsimp only [fp_div]
    ring
  have hdw_dp : dwGraphDp B g b k p v = b * dw_dp_div := by
    unfold dwGraphDp
    dsimp only [dw_dp_div, S]
    ring
  have hdw_dv : dwGraphDv B g b k p v = b * dw_dv_div := by
    unfold dwGraphDv
    dsimp only [dw_dv_div, S]
    ring
  have hqfv : qfvField B g d b k α₂ γ₁ p v w σ = b ^ 2 * qfv_div := by
    unfold qfvField
    rw [hfp]
    change q * (k * b) * ((k * b) * μ - b * (v - w)) + (k * b) ^ 2 * (α₂ - γ₁ * q) * Z -
      q * B * (b ^ 2 * fp_div) / S = b ^ 2 * qfv_div
    dsimp only [qfv_div]
    ring
  have hw1_id : -S * w₁ / g + v * X₀ = 0 := by
    dsimp only [w₁, w1Jet, X₀, S]
    field_simp [hg, hS]
    ring
  have hw2_id : -S * w₂ / g - w₁ * X₀ - v * w₁ + B * k * w₁ = 0 := by
    dsimp only [w₂, w2Jet, w₁, w1Jet, X₀, S]
    field_simp [hg, hS]
    ring
  have hfw : fwField B g b k p v w = b ^ 3 * fw_div := by
    have hS' : S ≠ 0 := hS
    unfold fwField
    rw [hfp]
    have hdecomp : -S * (b * w₁ + b ^ 2 * w₂) / g +
        b * (v - (b * w₁ + b ^ 2 * w₂)) * (X₀ - (b * w₁ + b ^ 2 * w₂)) -
        B * (b ^ 2 * fp_div) / S =
        b * (-S * w₁ / g + v * X₀) +
        b ^ 2 * (-S * w₂ / g - w₁ * X₀ - v * w₁ + B * k * w₁) + b ^ 3 * fw_div := by
      dsimp only [fp_div, fw_div, X, w, wGraph, w₁, w₂]
      field_simp [hg, hS']
      ring
    change -S * (b * w₁ + b ^ 2 * w₂) / g +
        b * (v - (b * w₁ + b ^ 2 * w₂)) * (X₀ - (b * w₁ + b ^ 2 * w₂)) -
        B * (b ^ 2 * fp_div) / S = b ^ 3 * fw_div
    rw [hdecomp, hw1_id, hw2_id]
    ring
  refine ⟨q * (fw_div - dw_dp_div * fp_div) - dw_dv_div * qfv_div, ?_⟩
  dsimp only [invRes]
  rw [hfw, hfp, hdw_dp, hdw_dv, hqfv]
  ring

/-- Helper algebraic identities for the `b^2` and `b^3` coefficients of the reduced slow vector field. -/
lemma reduced_lead_first_x (B g d k p v : ℝ)
    (hB : B ≠ 0) (hg : g ≠ 0) (hd : d ≠ 0) (hk : k ≠ 0) (hS : B + g ≠ 0) :
    let S := B + g
    let cx := B * g ^ 2 / S ^ 2
    let cy := g ^ 2 / S
    let x := cx * p
    let y := cy * v
    let c := k * B * g / S
    (-d * k * S * w1Jet B g p v) * cx / (d * k) = -x * y ∧
    (-d * k * S * w2Jet B g k p v - d * B * k ^ 2 * (g * p / S) ^ 2) * cx / (d * k) =
      x * ((1 / g) * y ^ 2 + (1 / B) * x * y - c * y - k * x) := by
  intro S cx cy x y c
  have hS' : S ≠ 0 := hS
  constructor
  · dsimp only [x, y, cx, cy, w1Jet, S]
    field_simp [hB, hg, hd, hk, hS]
  · dsimp only [x, y, cx, cy, c, w2Jet, w1Jet]
    field_simp [hB, hg, hd, hk, hS']
    ring

lemma reduced_lead_first_z (B g d k α₂ γ₁ p v σ : ℝ)
    (hB : B ≠ 0) (hg : g ≠ 0) (hd : d ≠ 0) (hk : k ≠ 0) (hS : B + g ≠ 0) :
    let S := B + g
    let K := α₂ / d - γ₁
    let A := k * K
    let cx := B * g ^ 2 / S ^ 2
    let cy := g ^ 2 / S
    let x := cx * p
    let y := cy * v
    let z := A + y
    let c := k * B * g / S
    (d * k * (k * (-S * K / g ^ 2) - v) + k ^ 2 * d * K * (B * p / S) -
      B * (-d * k * S * w1Jet B g p v) / S) * cy / (d * k) = z * (x - 1) ∧
    (d * k * (k * (-σ * S * K / g ^ 2) + w1Jet B g p v) + k ^ 2 * d * K * w1Jet B g p v -
      B * (-d * k * S * w2Jet B g k p v - d * B * k ^ 2 * (g * p / S) ^ 2) / S) * cy / (d * k) =
      firstZ x z A (1 / g) (1 / B) c k σ := by
  intro S K A cx cy x y z c
  have hS' : S ≠ 0 := hS
  have hfx := (reduced_lead_first_x B g d k p v hB hg hd hk hS).2
  constructor
  · dsimp only [x, y, z, A, cx, cy, w1Jet]
    field_simp [hB, hg, hd, hk, hS']
    ring
  · have hsplit :
        (d * k * (k * (-σ * S * K / g ^ 2) + w1Jet B g p v) + k ^ 2 * d * K * w1Jet B g p v -
          B * (-d * k * S * w2Jet B g k p v - d * B * k ^ 2 * (g * p / S) ^ 2) / S) * cy / (d * k) =
        (1 + A) * (1 / B) * x * y -
        ((-d * k * S * w2Jet B g k p v - d * B * k ^ 2 * (g * p / S) ^ 2) * cx / (d * k)) - A * σ := by
      dsimp only [x, y, A, cx, cy, w1Jet]
      field_simp [hB, hg, hd, hk, hS']
      ring
    rw [hsplit, hfx]
    dsimp only [firstZ, firstX, z]
    ring

/-- On the quadratic slow-manifold jet `w = b*w₁ + b^2*w₂`, the scaled reduced vector field expands
exactly into the Lotka-Volterra Hamiltonian flow at `O(b^2)` and `(firstX, firstZ)` at `O(b^3)`,
with explicit `O(b^4)` remainders. -/
theorem reduced_vector_field_order4
    (B g d b k α₂ γ₁ p v σ : ℝ)
    (hB : B ≠ 0) (hg : g ≠ 0) (hd : d ≠ 0) (hk : k ≠ 0) (hS : B + g ≠ 0) :
    let S := B + g
    let K := α₂ / d - γ₁
    let A := k * K
    let w := wGraph B g b k p v
    let q := d + k * b * b * (g * p / S - w)
    let cx := B * g ^ 2 / S ^ 2
    let cy := g ^ 2 / S
    let x := cx * p
    let y := cy * v
    let z := A + y
    let c := k * B * g / S
    (∃ Rx : ℝ, q * fpField B g b k p w * cx / (d * k) =
      b ^ 2 * (-x * (z - A)) + b ^ 3 * firstX x z A (1 / g) (1 / B) c k + b ^ 4 * Rx) ∧
    (∃ Rz : ℝ, qfvField B g d b k α₂ γ₁ p v w σ * cy / (d * k) =
      b ^ 2 * (z * (x - 1)) + b ^ 3 * firstZ x z A (1 / g) (1 / B) c k σ + b ^ 4 * Rz) := by
  intro S K A w q cx cy x y z c
  let w₁ := w1Jet B g p v
  let w₂ := w2Jet B g k p v
  let X₀ := g * p / S
  let Z₀ := B * p / S
  let X := X₀ - w
  let Z := Z₀ + w
  let μ := -(1 + b * σ) * S * K / g ^ 2
  let X2_rem := -2 * X₀ * (w₁ + b * w₂) + b * (w₁ + b * w₂) ^ 2
  let fp_div := k * (-S * (w₁ + b * w₂) - B * k * b * X ^ 2)
  have hX2 : X ^ 2 = X₀ ^ 2 + b * X2_rem := by
    dsimp only [X, X₀, w, wGraph, w₁, w₂, X2_rem]
    ring
  have hfp_exp : fpField B g b k p w =
      b ^ 2 * (-k * S * w₁) + b ^ 3 * (-k * S * w₂ - B * k ^ 2 * X₀ ^ 2) +
      b ^ 4 * (-B * k ^ 2 * X2_rem) := by
    unfold fpField
    change (k * b) * (-S * (b * w₁ + b ^ 2 * w₂) - B * (k * b) * b * X ^ 2) = _
    rw [hX2]
    ring
  have hfp_div : fpField B g b k p w = b ^ 2 * fp_div := by
    unfold fpField
    change (k * b) * (-S * (b * w₁ + b ^ 2 * w₂) - B * (k * b) * b * X ^ 2) = b ^ 2 * fp_div
    dsimp only [fp_div]
    ring
  have hqfp : q * fpField B g b k p w =
      b ^ 2 * (-d * k * S * w₁) + b ^ 3 * (-d * k * S * w₂ - d * B * k ^ 2 * X₀ ^ 2) +
      b ^ 4 * (-d * B * k ^ 2 * X2_rem + k * X * fp_div) := by
    have hq_eq : q = d + k * b ^ 2 * X := by dsimp only [q, X, X₀]; ring
    have h1 := congrArg (d * ·) hfp_exp
    have h2 := congrArg (k * b ^ 2 * X * ·) hfp_div
    calc q * fpField B g b k p w
        = d * fpField B g b k p w + k * b ^ 2 * X * fpField B g b k p w := by rw [hq_eq]; ring
      _ = _ := by rw [h1, h2]; ring
  have ⟨hlead_x, hfirst_x⟩ := reduced_lead_first_x B g d k p v hB hg hd hk hS
  have ⟨hlead_z, hfirst_z⟩ := reduced_lead_first_z B g d k α₂ γ₁ p v σ hB hg hd hk hS
  have hRx : q * fpField B g b k p w * cx / (d * k) =
      b ^ 2 * (-x * (z - A)) + b ^ 3 * firstX x z A (1 / g) (1 / B) c k +
      b ^ 4 * ((-d * B * k ^ 2 * X2_rem + k * X * fp_div) * cx / (d * k)) := by
    rw [hqfp]
    have hdist : ∀ u₁ u₂ u₃ : ℝ, (b ^ 2 * u₁ + b ^ 3 * u₂ + b ^ 4 * u₃) * cx / (d * k) =
        b ^ 2 * (u₁ * cx / (d * k)) + b ^ 3 * (u₂ * cx / (d * k)) + b ^ 4 * (u₃ * cx / (d * k)) := by
      intro u₁ u₂ u₃; ring
    rw [hdist, hlead_x, hfirst_x]
    dsimp only [firstX, z]
    ring
  have hα_sub : α₂ - γ₁ * q = d * K - γ₁ * k * b ^ 2 * X := by
    dsimp only [q, X, X₀, K]
    field_simp [hd]
    ring
  have hqfv_exp : qfvField B g d b k α₂ γ₁ p v w σ =
      b ^ 2 * (d * k * (k * (-S * K / g ^ 2) - v) + k ^ 2 * d * K * Z₀ -
        B * (-d * k * S * w₁) / S) +
      b ^ 3 * (d * k * (k * (-σ * S * K / g ^ 2) + w₁) + k ^ 2 * d * K * w₁ -
        B * (-d * k * S * w₂ - d * B * k ^ 2 * X₀ ^ 2) / S) +
      b ^ 4 * (d * k * w₂ + k ^ 2 * X * (k * μ - (v - w)) +
        k ^ 2 * (d * K * w₂ - γ₁ * k * X * Z) -
        B * (-d * B * k ^ 2 * X2_rem + k * X * fp_div) / S) := by
    have hq_eq : q = d + k * b ^ 2 * X := by dsimp only [q, X, X₀]; ring
    have hZ_eq : Z = Z₀ + b * w₁ + b ^ 2 * w₂ := by dsimp only [Z, Z₀, w, wGraph, w₁, w₂]; ring
    have hμ_eq : μ = -S * K / g ^ 2 + b * (-σ * S * K / g ^ 2) := by dsimp only [μ]; ring
    have hterm1 : q * (k * b) * ((k * b) * μ - b * (v - w)) =
        b ^ 2 * (d * k * (k * (-S * K / g ^ 2) - v)) +
        b ^ 3 * (d * k * (k * (-σ * S * K / g ^ 2) + w₁)) +
        b ^ 4 * (d * k * w₂ + k ^ 2 * X * (k * μ - (v - w))) := by
      have hsub1 : d * (k * b) * ((k * b) * μ - b * (v - w)) =
          b ^ 2 * (d * k * (k * (-S * K / g ^ 2) - v)) +
          b ^ 3 * (d * k * (k * (-σ * S * K / g ^ 2) + w₁)) +
          b ^ 4 * (d * k * w₂) := by
        rw [hμ_eq, show w = b * w₁ + b ^ 2 * w₂ from rfl]
        ring
      calc q * (k * b) * ((k * b) * μ - b * (v - w))
          = d * (k * b) * ((k * b) * μ - b * (v - w)) +
            b ^ 4 * (k ^ 2 * X * (k * μ - (v - w))) := by rw [hq_eq]; ring
        _ = _ := by rw [hsub1]; ring
    have hterm2 : (k * b) ^ 2 * (α₂ - γ₁ * q) * Z =
        b ^ 2 * (k ^ 2 * d * K * Z₀) + b ^ 3 * (k ^ 2 * d * K * w₁) +
        b ^ 4 * (k ^ 2 * (d * K * w₂ - γ₁ * k * X * Z)) := by
      have hsub2 : (k * b) ^ 2 * (d * K) * Z =
          b ^ 2 * (k ^ 2 * d * K * Z₀) + b ^ 3 * (k ^ 2 * d * K * w₁) +
          b ^ 4 * (k ^ 2 * (d * K * w₂)) := by
        rw [hZ_eq]; ring
      calc (k * b) ^ 2 * (α₂ - γ₁ * q) * Z
          = (k * b) ^ 2 * (d * K) * Z - b ^ 4 * (k ^ 2 * (γ₁ * k * X * Z)) := by
              rw [hα_sub]; ring
        _ = _ := by rw [hsub2]; ring
    have hterm3 : q * B * fpField B g b k p w / S =
        b ^ 2 * (B * (-d * k * S * w₁) / S) +
        b ^ 3 * (B * (-d * k * S * w₂ - d * B * k ^ 2 * X₀ ^ 2) / S) +
        b ^ 4 * (B * (-d * B * k ^ 2 * X2_rem + k * X * fp_div) / S) := by
      rw [show q * B * fpField B g b k p w / S = B * (q * fpField B g b k p w) / S by ring, hqfp]
      ring
    unfold qfvField
    change q * (k * b) * ((k * b) * μ - b * (v - w)) + (k * b) ^ 2 * (α₂ - γ₁ * q) * Z -
      q * B * fpField B g b k p w / S = _
    rw [hterm1, hterm2, hterm3]
    ring
  refine ⟨⟨_, hRx⟩, ⟨(d * k * w₂ + k ^ 2 * X * (k * μ - (v - w)) +
      k ^ 2 * (d * K * w₂ - γ₁ * k * X * Z) -
      B * (-d * B * k ^ 2 * X2_rem + k * X * fp_div) / S) * cy / (d * k), ?_⟩⟩
  rw [hqfv_exp]
  have hdist : ∀ u₁ u₂ u₃ : ℝ, (b ^ 2 * u₁ + b ^ 3 * u₂ + b ^ 4 * u₃) * cy / (d * k) =
      b ^ 2 * (u₁ * cy / (d * k)) + b ^ 3 * (u₂ * cy / (d * k)) + b ^ 4 * (u₃ * cy / (d * k)) := by
    intro u₁ u₂ u₃; ring
  rw [hdist, hlead_z, hfirst_z]

/-! ## Section 2: Exact Return-Energy Cycle Integral -/

/-- Instantaneous first-order energy drift `(1 - 1/x) F + (1 - A/z) G`. -/
noncomputable def drift (x z A u v c k σ : ℝ) : ℝ :=
  (1 - 1 / x) * firstX x z A u v c k + (1 - A / z) * firstZ x z A u v c k σ

/-- Reduced moment integrand `(v - u)(z - A)^2 + (σ + ell)(z - A)^2 / z`. -/
noncomputable def moments (z A u v c k σ : ℝ) : ℝ :=
  (v - u) * (z - A) ^ 2 + (σ + ell A u c k) * ((z - A) ^ 2 / z)

/-- Explicit primitive whose orbital time derivative equals `drift - moments`. -/
noncomputable def primitive (x z A u v c k σ : ℝ) : ℝ :=
  v / 2 * (x + z) ^ 2 - (ell A u c k + A * u + (A + 1) * v) * x -
    (ell A u c k + A * v) * z + (A * (A * v + k) * x - A ^ 2 * ell A u c k) / z +
    (ell A u c k + A * u - A * v + σ - k * (1 + 1 / A)) * Real.log x

theorem primitive_rate {x z : ℝ → ℝ} {t A u v c k σ : ℝ}
    (hA : A ≠ 0) (hx : x t ≠ 0) (hz : z t ≠ 0)
    (dx : HasDerivAt x (-x t * (z t - A)) t)
    (dz : HasDerivAt z (z t * (x t - 1)) t) :
    HasDerivAt (fun s => primitive (x s) (z s) A u v c k σ)
      (drift (x t) (z t) A u v c k σ - moments (z t) A u v c k σ) t := by
  let L := ell A u c k
  have d₁ := (((dx.add dz).pow 2).const_mul (v / 2)).sub
    (dx.const_mul (L + A * u + (A + 1) * v))
  have d₂ := ((dx.const_mul (A * (A * v + k))).sub_const (A ^ 2 * L)).div dz hz
  have d₃ := (dx.log hx).const_mul (L + A * u - A * v + σ - k * (1 + 1 / A))
  have d := (((d₁.sub (dz.const_mul (L + A * v))).add d₂).add d₃)
  apply d.congr_deriv
  dsimp [drift, firstX, firstZ, moments, ell, L]
  field_simp [hA, hx, hz]
  ring

/-- Exact first-order return-energy integral along any positive periodic orbit of the leading flow. -/
theorem cycle_integral {x z : ℝ → ℝ} {T A u v c k σ : ℝ}
    (hA : 0 < A) (hx : ∀ t, 0 < x t) (hz : ∀ t, 0 < z t)
    (dx : ∀ t, HasDerivAt x (-x t * (z t - A)) t)
    (dz : ∀ t, HasDerivAt z (z t * (x t - 1)) t)
    (xT : x T = x 0) (zT : z T = z 0) :
    (∫ t in (0 : ℝ)..T, drift (x t) (z t) A u v c k σ) =
      (v - u) * (∫ t in (0 : ℝ)..T, (z t - A) ^ 2) +
      (σ + ell A u c k) * (∫ t in (0 : ℝ)..T, (z t - A) ^ 2 / z t) := by
  have X : Continuous x := continuous_iff_continuousAt.mpr (fun t => (dx t).continuousAt)
  have Z : Continuous z := continuous_iff_continuousAt.mpr (fun t => (dz t).continuousAt)
  have hn : ∀ t, z t ≠ 0 := fun t => (hz t).ne'
  have hm : ∀ t, x t ≠ 0 := fun t => (hx t).ne'
  have CJ : Continuous (fun t => (z t - A) ^ 2) := (Z.sub continuous_const).pow _
  have CI : Continuous (fun t => (z t - A) ^ 2 / z t) := CJ.div Z hn
  have CM : Continuous (fun t => moments (z t) A u v c k σ) :=
    (continuous_const.mul CJ).add (continuous_const.mul CI)
  have CF : Continuous (fun t => firstX (x t) (z t) A u v c k) := by
    unfold firstX
    fun_prop
  have CG : Continuous (fun t => firstZ (x t) (z t) A u v c k σ) := by
    unfold firstZ
    fun_prop
  have CD : Continuous (fun t => drift (x t) (z t) A u v c k σ) :=
    ((continuous_const.sub (continuous_const.div X hm)).mul CF).add
      ((continuous_const.sub (continuous_const.div Z hn)).mul CG)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := T)
    (fun t _ => primitive_rate (σ := σ) (u := u) (v := v) (c := c) (k := k)
      hA.ne' (hm t) (hn t) (dx t) (dz t))
    ((CD.sub CM).intervalIntegrable _ _)
  rw [xT, zT, sub_self, intervalIntegral.integral_sub
    (CD.intervalIntegrable _ _) (CM.intervalIntegrable _ _), sub_eq_zero] at e
  rw [e]
  unfold moments
  have iJ : IntervalIntegrable (fun t => (v - u) * (z t - A) ^ 2) volume 0 T :=
    (continuous_const.mul CJ).intervalIntegrable _ _
  have iI : IntervalIntegrable (fun t => (σ + ell A u c k) * ((z t - A) ^ 2 / z t)) volume 0 T :=
    (continuous_const.mul CI).intervalIntegrable _ _
  rw [intervalIntegral.integral_add iJ iI, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-! ## Section 3: Lotka-Volterra Potential `φ(t) = e^t - 1 - t` and Its Inverse Branches -/

/-- One-dimensional Lotka-Volterra potential `φ(t) = e^t - 1 - t`. -/
noncomputable def φ (t : ℝ) : ℝ :=
  Real.exp t - 1 - t

lemma φ_zero : φ 0 = 0 := by
  simp [φ]

lemma φ_nonneg (t : ℝ) : 0 ≤ φ t := by
  unfold φ
  linarith [Real.add_one_le_exp t]

lemma φ_continuous : Continuous φ := by
  unfold φ
  fun_prop

lemma hasDerivAt_φ (t : ℝ) : HasDerivAt φ (Real.exp t - 1) t := by
  have h := ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)
  exact h.congr_of_eventuallyEq (Eventually.of_forall (fun _ => rfl))

lemma φ_convex : ConvexOn ℝ univ φ := by
  have h1 : ConvexOn ℝ univ Real.exp := convexOn_exp
  have h2 : ConvexOn ℝ univ (fun t : ℝ => (-1 : ℝ) + (-t)) :=
    (convexOn_const (-1 : ℝ) convex_univ).add (concaveOn_id convex_univ).neg
  have h3 := h1.add h2
  refine h3.congr (fun t _ => ?_)
  simp [φ]
  ring

lemma φ_strictMonoOn_Ici : StrictMonoOn φ (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact φ_continuous.continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_φ x).deriv]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)

lemma φ_strictAntiOn_Iic : StrictAntiOn φ (Iic 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic 0)
  · exact φ_continuous.continuousOn
  · intro x hx
    rw [interior_Iic] at hx
    rw [(hasDerivAt_φ x).deriv]
    exact sub_neg.mpr (Real.exp_lt_one_iff.mpr hx)

lemma φ_pos_of_ne_zero {t : ℝ} (ht : t ≠ 0) : 0 < φ t := by
  rcases lt_or_gt_of_ne ht with h | h
  · simpa [φ_zero] using φ_strictAntiOn_Iic (mem_Iic.mpr h.le) (mem_Iic.mpr le_rfl) h
  · simpa [φ_zero] using φ_strictMonoOn_Ici (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h

lemma φ_ge_half_sq_of_nonneg {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 2 ≤ φ t := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  unfold φ
  linarith

lemma φ_gt_neg_sub_one (t : ℝ) : -1 - t < φ t := by
  unfold φ
  linarith [Real.exp_pos t]

lemma exists_unique_pos_φ (s : ℝ) (hs : 0 ≤ s) : ∃! t : ℝ, 0 ≤ t ∧ φ t = s := by
  have hle : φ 0 ≤ s := by simpa [φ_zero] using hs
  have hge : s ≤ φ (Real.sqrt (2 * s)) := by
    have hsq := φ_ge_half_sq_of_nonneg (Real.sqrt_nonneg (2 * s))
    have h2 : (Real.sqrt (2 * s)) ^ 2 = 2 * s := Real.sq_sqrt (by linarith)
    linarith
  have ⟨t, ht, hft⟩ := intermediate_value_Icc (Real.sqrt_nonneg (2 * s))
    φ_continuous.continuousOn ⟨hle, hge⟩
  refine ⟨t, ⟨ht.1, hft⟩, ?_⟩
  intro y ⟨hy0, hfy⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (φ_strictMonoOn_Ici hy0 ht.1 hlt).ne (hfy.trans hft.symm)
  · exact (φ_strictMonoOn_Ici ht.1 hy0 hgt).ne (hft.trans hfy.symm)

lemma exists_unique_neg_φ (s : ℝ) (hs : 0 ≤ s) : ∃! t : ℝ, t ≤ 0 ∧ φ t = s := by
  have hle : φ 0 ≤ s := by simpa [φ_zero] using hs
  have hge : s ≤ φ (-(s + 1)) := by
    have h := φ_gt_neg_sub_one (-(s + 1))
    linarith
  have hleft : -(s + 1) ≤ (0 : ℝ) := by linarith
  have ⟨t, ht, hft⟩ := intermediate_value_Icc' hleft
    φ_continuous.continuousOn ⟨hle, hge⟩
  refine ⟨t, ⟨ht.2, hft⟩, ?_⟩
  intro y ⟨hy0, hfy⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (φ_strictAntiOn_Iic hy0 ht.2 hlt).ne' (hfy.trans hft.symm)
  · exact (φ_strictAntiOn_Iic ht.2 hy0 hgt).ne' (hft.trans hfy.symm)

/-- Nonnegative inverse branch `φPosInv(s) ≥ 0` of `φ` (extended by `0` for `s < 0`). -/
noncomputable def φPosInv (s : ℝ) : ℝ :=
  if hs : 0 ≤ s then (exists_unique_pos_φ s hs).choose else 0

/-- Nonpositive inverse branch `φNegInv(s) ≤ 0` of `φ` (extended by `0` for `s < 0`). -/
noncomputable def φNegInv (s : ℝ) : ℝ :=
  if hs : 0 ≤ s then (exists_unique_neg_φ s hs).choose else 0

lemma φPosInv_of_nonpos {s : ℝ} (hs : s ≤ 0) : φPosInv s = 0 := by
  rcases hs.lt_or_eq with h | rfl
  · simp [φPosInv, not_le.mpr h]
  · simp only [φPosInv, le_refl, ↓reduceDIte]
    exact (exists_unique_pos_φ 0 le_rfl).unique
      (exists_unique_pos_φ 0 le_rfl).choose_spec.1 ⟨le_rfl, φ_zero⟩

lemma φNegInv_of_nonpos {s : ℝ} (hs : s ≤ 0) : φNegInv s = 0 := by
  rcases hs.lt_or_eq with h | rfl
  · simp [φNegInv, not_le.mpr h]
  · simp only [φNegInv, le_refl, ↓reduceDIte]
    exact (exists_unique_neg_φ 0 le_rfl).unique
      (exists_unique_neg_φ 0 le_rfl).choose_spec.1 ⟨le_rfl, φ_zero⟩

lemma φPosInv_nonneg (s : ℝ) : 0 ≤ φPosInv s := by
  by_cases hs : 0 ≤ s
  · simp only [φPosInv, hs, ↓reduceDIte]
    exact (exists_unique_pos_φ s hs).choose_spec.1.1
  · simp [φPosInv, hs]

lemma φNegInv_nonpos (s : ℝ) : φNegInv s ≤ 0 := by
  by_cases hs : 0 ≤ s
  · simp only [φNegInv, hs, ↓reduceDIte]
    exact (exists_unique_neg_φ s hs).choose_spec.1.1
  · simp [φNegInv, hs]

lemma φ_φPosInv {s : ℝ} (hs : 0 ≤ s) : φ (φPosInv s) = s := by
  simp only [φPosInv, hs, ↓reduceDIte]
  exact (exists_unique_pos_φ s hs).choose_spec.1.2

lemma φ_φNegInv {s : ℝ} (hs : 0 ≤ s) : φ (φNegInv s) = s := by
  simp only [φNegInv, hs, ↓reduceDIte]
  exact (exists_unique_neg_φ s hs).choose_spec.1.2

lemma φPosInv_φ {t : ℝ} (ht : 0 ≤ t) : φPosInv (φ t) = t := by
  have hs : 0 ≤ φ t := φ_nonneg t
  simp only [φPosInv, hs, ↓reduceDIte]
  exact (exists_unique_pos_φ (φ t) hs).unique
    (exists_unique_pos_φ (φ t) hs).choose_spec.1 ⟨ht, rfl⟩

lemma φNegInv_φ {t : ℝ} (ht : t ≤ 0) : φNegInv (φ t) = t := by
  have hs : 0 ≤ φ t := φ_nonneg t
  simp only [φNegInv, hs, ↓reduceDIte]
  exact (exists_unique_neg_φ (φ t) hs).unique
    (exists_unique_neg_φ (φ t) hs).choose_spec.1 ⟨ht, rfl⟩

lemma φPosInv_pos {s : ℝ} (hs : 0 < s) : 0 < φPosInv s := by
  refine lt_of_le_of_ne (φPosInv_nonneg s) ?_
  intro h
  have := φ_φPosInv hs.le
  rw [← h, φ_zero] at this
  linarith

lemma φNegInv_neg {s : ℝ} (hs : 0 < s) : φNegInv s < 0 := by
  refine lt_of_le_of_ne (φNegInv_nonpos s) ?_
  intro h
  have := φ_φNegInv hs.le
  rw [h, φ_zero] at this
  linarith

lemma φPosInv_strictMonoOn : StrictMonoOn φPosInv (Ici 0) := by
  intro a ha b hb hab
  by_contra h
  have hle : φPosInv b ≤ φPosInv a := not_lt.mp h
  have := φ_strictMonoOn_Ici.monotoneOn (φPosInv_nonneg b) (φPosInv_nonneg a) hle
  rw [φ_φPosInv hb, φ_φPosInv ha] at this
  linarith

lemma φNegInv_strictAntiOn : StrictAntiOn φNegInv (Ici 0) := by
  intro a ha b hb hab
  by_contra h
  have hle : φNegInv a ≤ φNegInv b := not_lt.mp h
  have := φ_strictAntiOn_Iic.antitoneOn (φNegInv_nonpos a) (φNegInv_nonpos b) hle
  rw [φ_φNegInv ha, φ_φNegInv hb] at this
  linarith

lemma φPosInv_mono : Monotone φPosInv := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact φPosInv_strictMonoOn.monotoneOn ha (ha.trans hab) hab
  · rw [φPosInv_of_nonpos (le_of_not_ge ha)]
    exact φPosInv_nonneg b

lemma φNegInv_anti : Antitone φNegInv := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact φNegInv_strictAntiOn.antitoneOn ha (ha.trans hab) hab
  · rw [φNegInv_of_nonpos (le_of_not_ge ha)]
    exact φNegInv_nonpos b

lemma φ_le_iff {u s : ℝ} (hs : 0 ≤ s) : φ u ≤ s ↔ u ∈ Icc (φNegInv s) (φPosInv s) := by
  constructor
  · intro h
    constructor
    · by_cases hu : u ≤ 0
      · have := φNegInv_anti h
        rwa [φNegInv_φ hu] at this
      · exact (φNegInv_nonpos s).trans (le_of_not_ge hu)
    · by_cases hu : 0 ≤ u
      · have := φPosInv_mono h
        rwa [φPosInv_φ hu] at this
      · exact (le_of_not_ge hu).trans (φPosInv_nonneg s)
  · rintro ⟨hl, hr⟩
    by_cases hu : 0 ≤ u
    · have := φ_strictMonoOn_Ici.monotoneOn hu (φPosInv_nonneg s) hr
      rwa [φ_φPosInv hs] at this
    · have := φ_strictAntiOn_Iic.antitoneOn (φNegInv_nonpos s) (le_of_not_ge hu) hl
      rwa [φ_φNegInv hs] at this

lemma φ_lt_iff {u s : ℝ} (hs : 0 < s) : φ u < s ↔ u ∈ Ioo (φNegInv s) (φPosInv s) := by
  constructor
  · intro h
    constructor
    · by_cases hu : u ≤ 0
      · have := φNegInv_strictAntiOn (φ_nonneg u) hs.le h
        rwa [φNegInv_φ hu] at this
      · exact (φNegInv_neg hs).trans (lt_of_not_ge hu)
    · by_cases hu : 0 ≤ u
      · have := φPosInv_strictMonoOn (φ_nonneg u) hs.le h
        rwa [φPosInv_φ hu] at this
      · exact (lt_of_not_ge hu).trans (φPosInv_pos hs)
  · rintro ⟨hl, hr⟩
    by_cases hu : 0 ≤ u
    · have := φ_strictMonoOn_Ici hu (φPosInv_nonneg s) hr
      rwa [φ_φPosInv hs.le] at this
    · have := φ_strictAntiOn_Iic (φNegInv_nonpos s) (le_of_not_ge hu) hl
      rwa [φ_φNegInv hs.le] at this

lemma φPosInv_le_sqrt {s : ℝ} (hs : 0 ≤ s) : φPosInv s ≤ Real.sqrt (2 * s) := by
  have h1 := φ_ge_half_sq_of_nonneg (φPosInv_nonneg s)
  rw [φ_φPosInv hs] at h1
  have h2 : (φPosInv s) ^ 2 ≤ 2 * s := by linarith
  have h3 := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (φPosInv_nonneg s)] at h3

lemma neg_sub_one_le_φNegInv {s : ℝ} (hs : 0 ≤ s) : -(s + 1) ≤ φNegInv s := by
  have h := φ_gt_neg_sub_one (φNegInv s)
  rw [φ_φNegInv hs] at h
  linarith

lemma continuous_φPosInv : Continuous φPosInv := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [Metric.continuousAt_iff]
  intro ε hε
  by_cases hs : s < 0
  · refine ⟨-s, neg_pos.mpr hs, ?_⟩
    intro x hx
    have hx0 : x ≤ 0 := by
      rw [Real.dist_eq, abs_lt] at hx
      linarith
    simp [φPosInv_of_nonpos hx0, φPosInv_of_nonpos hs.le, hε]
  · push Not at hs
    let t := φPosInv s
    have ht0 : 0 ≤ t := φPosInv_nonneg s
    have hR : s < φ (t + ε / 2) := by
      have hlt : t < t + ε / 2 := by linarith
      have := φ_strictMonoOn_Ici (mem_Ici.mpr ht0) (mem_Ici.mpr (by linarith)) hlt
      rwa [φ_φPosInv hs] at this
    by_cases hs0 : s = 0
    · subst hs0
      refine ⟨φ (ε / 2), φ_pos_of_ne_zero (by linarith), ?_⟩
      intro x hx
      rw [Real.dist_eq] at hx ⊢
      rw [φPosInv_of_nonpos le_rfl, sub_zero, abs_of_nonneg (φPosInv_nonneg x)]
      by_cases hx0 : 0 ≤ x
      · have hxlt : x < φ (ε / 2) := by
          rw [abs_lt] at hx
          linarith
        have := φPosInv_strictMonoOn (mem_Ici.mpr hx0) (mem_Ici.mpr (φ_nonneg _)) hxlt
        rw [φPosInv_φ (by linarith)] at this
        linarith
      · rw [φPosInv_of_nonpos (le_of_not_ge hx0)]
        exact hε
    · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have htpos : 0 < t := φPosInv_pos hspos
      let tL := max 0 (t - ε / 2)
      have htL_lt : tL < t := max_lt htpos (by linarith)
      have hL : φ tL < s := by
        have := φ_strictMonoOn_Ici (mem_Ici.mpr (le_max_left 0 _)) (mem_Ici.mpr ht0) htL_lt
        rwa [φ_φPosInv hs] at this
      let δ := min (s - φ tL) (φ (t + ε / 2) - s)
      have hδ : 0 < δ := lt_min (sub_pos.mpr hL) (sub_pos.mpr hR)
      refine ⟨δ, hδ, ?_⟩
      intro x hx
      rw [Real.dist_eq, abs_lt] at hx
      have hδ1 : δ ≤ s - φ tL := min_le_left _ _
      have hδ2 : δ ≤ φ (t + ε / 2) - s := min_le_right _ _
      have hx_lo : φ tL < x := by linarith
      have hx_hi : x < φ (t + ε / 2) := by linarith
      have hx0 : 0 ≤ x := (φ_nonneg tL).trans hx_lo.le
      have h1 : tL < φPosInv x := by
        have := φPosInv_strictMonoOn (φ_nonneg tL) hx0 hx_lo
        rwa [φPosInv_φ (le_max_left 0 _)] at this
      have h2 : φPosInv x < t + ε / 2 := by
        have := φPosInv_strictMonoOn hx0 (φ_nonneg _) hx_hi
        rwa [φPosInv_φ (by linarith)] at this
      have h3 : t - ε / 2 ≤ tL := le_max_right 0 _
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith

lemma continuous_φNegInv : Continuous φNegInv := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [Metric.continuousAt_iff]
  intro ε hε
  by_cases hs : s < 0
  · refine ⟨-s, neg_pos.mpr hs, ?_⟩
    intro x hx
    have hx0 : x ≤ 0 := by
      rw [Real.dist_eq, abs_lt] at hx
      linarith
    simp [φNegInv_of_nonpos hx0, φNegInv_of_nonpos hs.le, hε]
  · push Not at hs
    let t := φNegInv s
    have ht0 : t ≤ 0 := φNegInv_nonpos s
    have hR : s < φ (t - ε / 2) := by
      have hlt : t - ε / 2 < t := by linarith
      have := φ_strictAntiOn_Iic (mem_Iic.mpr (by linarith)) (mem_Iic.mpr ht0) hlt
      rwa [φ_φNegInv hs] at this
    by_cases hs0 : s = 0
    · subst hs0
      refine ⟨φ (-(ε / 2)), φ_pos_of_ne_zero (by linarith), ?_⟩
      intro x hx
      rw [Real.dist_eq] at hx ⊢
      rw [φNegInv_of_nonpos le_rfl, sub_zero, abs_of_nonpos (φNegInv_nonpos x)]
      by_cases hx0 : 0 ≤ x
      · have hxlt : x < φ (-(ε / 2)) := by
          rw [abs_lt] at hx
          linarith
        have := φNegInv_strictAntiOn (mem_Ici.mpr hx0) (mem_Ici.mpr (φ_nonneg _)) hxlt
        rw [φNegInv_φ (by linarith)] at this
        linarith
      · rw [φNegInv_of_nonpos (le_of_not_ge hx0)]
        linarith
    · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have htneg : t < 0 := φNegInv_neg hspos
      let tU := min 0 (t + ε / 2)
      have ht_lt : t < tU := lt_min htneg (by linarith)
      have hL : φ tU < s := by
        have := φ_strictAntiOn_Iic (mem_Iic.mpr ht0) (mem_Iic.mpr (min_le_left 0 _)) ht_lt
        rwa [φ_φNegInv hs] at this
      let δ := min (s - φ tU) (φ (t - ε / 2) - s)
      have hδ : 0 < δ := lt_min (sub_pos.mpr hL) (sub_pos.mpr hR)
      refine ⟨δ, hδ, ?_⟩
      intro x hx
      rw [Real.dist_eq, abs_lt] at hx
      have hδ1 : δ ≤ s - φ tU := min_le_left _ _
      have hδ2 : δ ≤ φ (t - ε / 2) - s := min_le_right _ _
      have hx_lo : φ tU < x := by linarith
      have hx_hi : x < φ (t - ε / 2) := by linarith
      have hx0 : 0 ≤ x := (φ_nonneg tU).trans hx_lo.le
      have h1 : φNegInv x < tU := by
        have := φNegInv_strictAntiOn (φ_nonneg tU) hx0 hx_lo
        rwa [φNegInv_φ (min_le_left 0 _)] at this
      have h2 : t - ε / 2 < φNegInv x := by
        have := φNegInv_strictAntiOn hx0 (φ_nonneg _) hx_hi
        rwa [φNegInv_φ (by linarith)] at this
      have h3 : tU ≤ t + ε / 2 := min_le_right 0 _
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith

lemma hasDerivAt_φPosInv {s : ℝ} (hs : 0 < s) :
    HasDerivAt φPosInv (Real.exp (φPosInv s) - 1)⁻¹ s := by
  have hd : Real.exp (φPosInv s) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (φPosInv_pos hs))).ne'
  refine HasDerivAt.of_local_left_inverse continuous_φPosInv.continuousAt
    (hasDerivAt_φ (φPosInv s)) hd ?_
  filter_upwards [Ioi_mem_nhds hs] with y hy
  exact φ_φPosInv (le_of_lt hy)

lemma hasDerivAt_φNegInv {s : ℝ} (hs : 0 < s) :
    HasDerivAt φNegInv (Real.exp (φNegInv s) - 1)⁻¹ s := by
  have hd : Real.exp (φNegInv s) - 1 ≠ 0 :=
    (sub_neg.mpr (Real.exp_lt_one_iff.mpr (φNegInv_neg hs))).ne
  refine HasDerivAt.of_local_left_inverse continuous_φNegInv.continuousAt
    (hasDerivAt_φ (φNegInv s)) hd ?_
  filter_upwards [Ioi_mem_nhds hs] with y hy
  exact φ_φNegInv (le_of_lt hy)

/-! ## Section 4: Vertical Slices, Exact Pointwise Convolution ODE, and Area Functions -/

/-- Unweighted vertical slice length `g_slice(q) = φ₊⁻¹(q) - φ₋⁻¹(q)` (zero for `q ≤ 0`). -/
noncomputable def gSlice (q : ℝ) : ℝ :=
  φPosInv q - φNegInv q

/-- Weighted vertical slice `f_slice(q) = e^{-φ₋⁻¹(q)} - e^{-φ₊⁻¹(q)}` (zero for `q ≤ 0`). -/
noncomputable def fSlice (q : ℝ) : ℝ :=
  Real.exp (-φNegInv q) - Real.exp (-φPosInv q)

lemma gSlice_of_nonpos {q : ℝ} (hq : q ≤ 0) : gSlice q = 0 := by
  simp [gSlice, φPosInv_of_nonpos hq, φNegInv_of_nonpos hq]

lemma fSlice_of_nonpos {q : ℝ} (hq : q ≤ 0) : fSlice q = 0 := by
  simp [fSlice, φPosInv_of_nonpos hq, φNegInv_of_nonpos hq]

lemma gSlice_nonneg (q : ℝ) : 0 ≤ gSlice q := by
  unfold gSlice
  linarith [φPosInv_nonneg q, φNegInv_nonpos q]

lemma gSlice_pos {q : ℝ} (hq : 0 < q) : 0 < gSlice q := by
  unfold gSlice
  linarith [φPosInv_pos hq, φNegInv_neg hq]

lemma fSlice_nonneg (q : ℝ) : 0 ≤ fSlice q := by
  unfold fSlice
  have hle : -φPosInv q ≤ -φNegInv q := by
    linarith [φPosInv_nonneg q, φNegInv_nonpos q]
  linarith [Real.exp_le_exp.mpr hle]

lemma gSlice_mono : Monotone gSlice := by
  intro a b hab
  unfold gSlice
  linarith [φPosInv_mono hab, φNegInv_anti hab]

lemma continuous_gSlice : Continuous gSlice :=
  continuous_φPosInv.sub continuous_φNegInv

lemma continuous_fSlice : Continuous fSlice :=
  (Real.continuous_exp.comp continuous_φNegInv.neg).sub
    (Real.continuous_exp.comp continuous_φPosInv.neg)

/-- Pointwise exact ODE: `d/dq [e^{-q} (fSlice q - gSlice q)] = e^{-q} gSlice q` for `q > 0`. -/
lemma hasDerivAt_exp_neg_sub_slice {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun s => Real.exp (-s) * (fSlice s - gSlice s))
      (Real.exp (-q) * gSlice q) q := by
  have dp := hasDerivAt_φPosInv hq
  have dn := hasDerivAt_φNegInv hq
  have de : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-q)) q := by
    have h := (Real.hasDerivAt_exp (-q)).comp q (hasDerivAt_id q).neg
    simpa [Function.comp_def] using h
  have df : HasDerivAt fSlice
      (Real.exp (-φNegInv q) * -(Real.exp (φNegInv q) - 1)⁻¹ -
        Real.exp (-φPosInv q) * -(Real.exp (φPosInv q) - 1)⁻¹) q := by
    unfold fSlice
    exact ((Real.hasDerivAt_exp (-φNegInv q)).comp q dn.neg).sub
      ((Real.hasDerivAt_exp (-φPosInv q)).comp q dp.neg)
  have dg : HasDerivAt gSlice
      ((Real.exp (φPosInv q) - 1)⁻¹ - (Real.exp (φNegInv q) - 1)⁻¹) q :=
    dp.sub dn
  have hprod := (de.mul (df.sub dg)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  apply hprod.congr_deriv
  have h1 : Real.exp (φPosInv q) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (φPosInv_pos hq))).ne'
  have h2 : Real.exp (φNegInv q) - 1 ≠ 0 :=
    (sub_neg.mpr (Real.exp_lt_one_iff.mpr (φNegInv_neg hq))).ne
  have he1 : Real.exp (-φPosInv q) * Real.exp (φPosInv q) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he2 : Real.exp (-φNegInv q) * Real.exp (φNegInv q) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hf_sub_g :
      (Real.exp (-φNegInv q) * -(Real.exp (φNegInv q) - 1)⁻¹ -
        Real.exp (-φPosInv q) * -(Real.exp (φPosInv q) - 1)⁻¹) -
      ((Real.exp (φPosInv q) - 1)⁻¹ - (Real.exp (φNegInv q) - 1)⁻¹) =
      fSlice q := by
    unfold fSlice
    field_simp [h1, h2]
    linear_combination -(Real.exp (φPosInv q) - 1) * he2 + (Real.exp (φNegInv q) - 1) * he1
  rw [hf_sub_g]
  dsimp [Pi.sub_apply]
  ring

/-- Pointwise exact convolution formula: `fSlice(q) = gSlice(q) + ∫_0^q e^r gSlice(q - r) dr` for `q ≥ 0`. -/
lemma fSlice_eq_gSlice_add_conv {q : ℝ} (hq : 0 ≤ q) :
    fSlice q = gSlice q + ∫ r in (0 : ℝ)..q, Real.exp r * gSlice (q - r) := by
  rcases hq.eq_or_lt with rfl | hqpos
  · simp [fSlice_of_nonpos le_rfl, gSlice_of_nonpos le_rfl]
  · let F : ℝ → ℝ := fun s => Real.exp (-s) * (fSlice s - gSlice s)
    let G : ℝ → ℝ := fun s => Real.exp (-s) * gSlice s
    have hFcont : Continuous F := by
      unfold F
      exact (Real.continuous_exp.comp continuous_neg).mul (continuous_fSlice.sub continuous_gSlice)
    have hGcont : Continuous G := by
      unfold G
      exact (Real.continuous_exp.comp continuous_neg).mul continuous_gSlice
    have hstep : ∀ ε ∈ Ioo (0 : ℝ) q,
        F q - F ε = ∫ s in ε..q, G s := by
      intro ε hε
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (a := ε) (b := q) ?_
        (hGcont.intervalIntegrable ε q)
      intro x hx
      rw [Set.uIcc_of_le hε.2.le] at hx
      exact hasDerivAt_exp_neg_sub_slice (lt_of_lt_of_le hε.1 hx.1)
    have hLimL : Tendsto (fun ε => F q - F ε) (𝓝[>] 0) (𝓝 (F q - F 0)) := by
      have h0 : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
        hFcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.sub h0
    have hLimR : Tendsto (fun ε => ∫ s in ε..q, G s) (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..q, G s)) := by
      have hc : Continuous (fun ε => ∫ s in ε..q, G s) := by
        have h1 : Continuous (fun ε => -(∫ s in q..ε, G s)) :=
          (intervalIntegral.continuous_primitive (fun a b => hGcont.intervalIntegrable a b) q).neg
        refine h1.congr (fun ε => ?_)
        rw [intervalIntegral.integral_symm]
        ring
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hEq : F q - F 0 = ∫ s in (0 : ℝ)..q, G s := by
      refine tendsto_nhds_unique_of_eventuallyEq hLimL hLimR ?_
      filter_upwards [Ioo_mem_nhdsGT hqpos] with ε hε
      exact hstep ε hε
    have hF0 : F 0 = 0 := by
      simp [F, fSlice_of_nonpos le_rfl, gSlice_of_nonpos le_rfl]
    rw [hF0, sub_zero] at hEq
    have hmul : fSlice q - gSlice q = Real.exp q * ∫ s in (0 : ℝ)..q, G s := by
      have := congrArg (fun z => Real.exp q * z) hEq
      dsimp [F] at this
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
      exact this
    have hsub : Real.exp q * ∫ s in (0 : ℝ)..q, G s =
        ∫ r in (0 : ℝ)..q, Real.exp r * gSlice (q - r) := by
      rw [← intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (f := fun s => Real.exp q * G s) q (a := (0 : ℝ)) (b := q)
      simp only [sub_zero, sub_self] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr (fun r _ => ?_)
      dsimp [G]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    linarith [hmul, hsub]

/-- Sublevel area `W(A, h) = ∬_{φ(u) + A φ(v) ≤ h} du dv` of the Lotka-Volterra Hamiltonian. -/
noncomputable def W (A h : ℝ) : ℝ :=
  ∫ u in φNegInv h..φPosInv h, gSlice ((h - φ u) / A)

/-- Weighted sublevel area `I_area(A, h) = ∬_{φ(u) + A φ(v) ≤ h} e^{-v} du dv`. -/
noncomputable def I_area (A h : ℝ) : ℝ :=
  ∫ u in φNegInv h..φPosInv h, fSlice ((h - φ u) / A)

lemma W_of_nonpos (A : ℝ) {h : ℝ} (hh : h ≤ 0) : W A h = 0 := by
  simp [W, φNegInv_of_nonpos hh, φPosInv_of_nonpos hh]

lemma I_area_of_nonpos (A : ℝ) {h : ℝ} (hh : h ≤ 0) : I_area A h = 0 := by
  simp [I_area, φNegInv_of_nonpos hh, φPosInv_of_nonpos hh]

lemma integral_eq_zero_of_forall_eq_zero {a b : ℝ} {f : ℝ → ℝ}
    (h : ∀ x ∈ Set.uIcc a b, f x = 0) : ∫ x in a..b, f x = 0 := by
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]

/-- Extending the integration interval outside `[φNegInv h, φPosInv h]` does not change `W(A, h)`. -/
lemma W_eq_integral_of_bounds {A h a b : ℝ} (hA : 0 < A) (hh : 0 ≤ h)
    (ha : a ≤ φNegInv h) (hb : φPosInv h ≤ b) :
    W A h = ∫ u in a..b, gSlice ((h - φ u) / A) := by
  have hcont : Continuous (fun u => gSlice ((h - φ u) / A)) :=
    continuous_gSlice.comp ((continuous_const.sub φ_continuous).div_const A)
  have hL : ∫ u in a..φNegInv h, gSlice ((h - φ u) / A) = 0 := by
    refine integral_eq_zero_of_forall_eq_zero (fun u hu => ?_)
    rw [Set.uIcc_of_le ha] at hu
    have hφ : h ≤ φ u := by
      have := φ_strictAntiOn_Iic.antitoneOn (hu.2.trans (φNegInv_nonpos h)) (φNegInv_nonpos h) hu.2
      rwa [φ_φNegInv hh] at this
    exact gSlice_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hφ) hA.le)
  have hR : ∫ u in φPosInv h..b, gSlice ((h - φ u) / A) = 0 := by
    refine integral_eq_zero_of_forall_eq_zero (fun u hu => ?_)
    rw [Set.uIcc_of_le hb] at hu
    have hφ : h ≤ φ u := by
      have := φ_strictMonoOn_Ici.monotoneOn (φPosInv_nonneg h) ((φPosInv_nonneg h).trans hu.1) hu.1
      rwa [φ_φPosInv hh] at this
    exact gSlice_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hφ) hA.le)
  have s1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable a (φNegInv h)) (hcont.intervalIntegrable (φNegInv h) (φPosInv h))
  have s2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable a (φPosInv h)) (hcont.intervalIntegrable (φPosInv h) b)
  unfold W
  linarith

/-- Extending the integration interval outside `[φNegInv h, φPosInv h]` does not change `I_area(A, h)`. -/
lemma I_area_eq_integral_of_bounds {A h a b : ℝ} (hA : 0 < A) (hh : 0 ≤ h)
    (ha : a ≤ φNegInv h) (hb : φPosInv h ≤ b) :
    I_area A h = ∫ u in a..b, fSlice ((h - φ u) / A) := by
  have hcont : Continuous (fun u => fSlice ((h - φ u) / A)) :=
    continuous_fSlice.comp ((continuous_const.sub φ_continuous).div_const A)
  have hL : ∫ u in a..φNegInv h, fSlice ((h - φ u) / A) = 0 := by
    refine integral_eq_zero_of_forall_eq_zero (fun u hu => ?_)
    rw [Set.uIcc_of_le ha] at hu
    have hφ : h ≤ φ u := by
      have := φ_strictAntiOn_Iic.antitoneOn (hu.2.trans (φNegInv_nonpos h)) (φNegInv_nonpos h) hu.2
      rwa [φ_φNegInv hh] at this
    exact fSlice_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hφ) hA.le)
  have hR : ∫ u in φPosInv h..b, fSlice ((h - φ u) / A) = 0 := by
    refine integral_eq_zero_of_forall_eq_zero (fun u hu => ?_)
    rw [Set.uIcc_of_le hb] at hu
    have hφ : h ≤ φ u := by
      have := φ_strictMonoOn_Ici.monotoneOn (φPosInv_nonneg h) ((φPosInv_nonneg h).trans hu.1) hu.1
      rwa [φ_φPosInv hh] at this
    exact fSlice_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hφ) hA.le)
  have s1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable a (φNegInv h)) (hcont.intervalIntegrable (φNegInv h) (φPosInv h))
  have s2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable a (φPosInv h)) (hcont.intervalIntegrable (φPosInv h) b)
  unfold I_area
  linarith

lemma W_nonneg {A : ℝ} (h : ℝ) : 0 ≤ W A h := by
  unfold W
  refine intervalIntegral.integral_nonneg ((φNegInv_nonpos h).trans (φPosInv_nonneg h)) ?_
  intro u _
  exact gSlice_nonneg _

lemma W_pos {A h : ℝ} (hA : 0 < A) (hh : 0 < h) : 0 < W A h := by
  unfold W
  have hcont : Continuous (fun u => gSlice ((h - φ u) / A)) :=
    continuous_gSlice.comp ((continuous_const.sub φ_continuous).div_const A)
  refine intervalIntegral.integral_pos (lt_trans (φNegInv_neg hh) (φPosInv_pos hh))
    hcont.continuousOn (fun u _ => gSlice_nonneg _) ?_
  refine ⟨0, ⟨(φNegInv_neg hh).le, (φPosInv_pos hh).le⟩, ?_⟩
  rw [φ_zero, sub_zero]
  exact gSlice_pos (div_pos hh hA)

lemma W_mono {A : ℝ} (hA : 0 < A) : Monotone (W A) := by
  intro h₁ h₂ hle
  by_cases h1 : h₁ ≤ 0
  · rw [W_of_nonpos A h1]
    exact W_nonneg h₂
  · push Not at h1
    have h2 : 0 ≤ h₂ := h1.le.trans hle
    have ha : φNegInv h₂ ≤ φNegInv h₁ := φNegInv_anti hle
    have hb : φPosInv h₁ ≤ φPosInv h₂ := φPosInv_mono hle
    rw [W_eq_integral_of_bounds hA h1.le ha hb]
    unfold W
    have hc1 : Continuous (fun u => gSlice ((h₁ - φ u) / A)) :=
      continuous_gSlice.comp ((continuous_const.sub φ_continuous).div_const A)
    have hc2 : Continuous (fun u => gSlice ((h₂ - φ u) / A)) :=
      continuous_gSlice.comp ((continuous_const.sub φ_continuous).div_const A)
    refine intervalIntegral.integral_mono_on ((φNegInv_nonpos h₂).trans (φPosInv_nonneg h₂))
      (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _) (fun u _ => ?_)
    exact gSlice_mono (div_le_div_of_nonneg_right (by linarith) hA.le)

lemma continuous_W {A : ℝ} (hA : 0 < A) : Continuous (W A) := by
  rw [continuous_iff_continuousAt]
  intro h₀
  let H := max h₀ 0 + 1
  have hH0 : 0 ≤ H := by positivity
  let a := φNegInv H
  let b := φPosInv H
  have hab : a ≤ b := (φNegInv_nonpos H).trans (φPosInv_nonneg H)
  let G : ℝ × ℝ → ℝ := fun p => gSlice ((p.1 - φ p.2) / A)
  have hGcont : Continuous G :=
    continuous_gSlice.comp ((continuous_fst.sub (φ_continuous.comp continuous_snd)).div_const A)
  have hK : IsCompact (Icc (h₀ - 1) H ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous hGcont.continuousOn
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L := b - a + 1
  have hL : 0 < L := by dsimp [L]; linarith
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc (ε / L) (div_pos hε hL)
  refine ⟨min δ (min (1 : ℝ) (H - h₀)), lt_min hδpos (lt_min one_pos (by dsimp [H]; linarith [le_max_left h₀ 0])), ?_⟩
  intro h hh
  rw [Real.dist_eq, abs_lt] at hh
  have hδ1 : min δ (min (1 : ℝ) (H - h₀)) ≤ δ := min_le_left _ _
  have hδ2 : min δ (min (1 : ℝ) (H - h₀)) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : min δ (min (1 : ℝ) (H - h₀)) ≤ H - h₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hh_mem : h ∈ Icc (h₀ - 1) H := ⟨by linarith, by linarith⟩
  have hh₀_mem : h₀ ∈ Icc (h₀ - 1) H := ⟨by linarith, by dsimp [H]; linarith [le_max_left h₀ 0]⟩
  have hW_eq : ∀ y ≤ H, W A y = ∫ u in a..b, G (y, u) := by
    intro y hy
    by_cases hy0 : 0 ≤ y
    · exact W_eq_integral_of_bounds hA hy0 (φNegInv_anti hy) (φPosInv_mono hy)
    · rw [W_of_nonpos A (le_of_not_ge hy0)]
      symm
      refine integral_eq_zero_of_forall_eq_zero (fun u _ => ?_)
      have : (y - φ u) / A ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [φ_nonneg u]) hA.le
      exact gSlice_of_nonpos this
  rw [Real.dist_eq, hW_eq h hh_mem.2, hW_eq h₀ hh₀_mem.2]
  have hc1 : Continuous (fun u => G (h, u)) := hGcont.comp (continuous_const.prodMk continuous_id)
  have hc2 : Continuous (fun u => G (h₀, u)) := hGcont.comp (continuous_const.prodMk continuous_id)
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := ε / L) (f := fun u => G (h, u) - G (h₀, u)) (fun u hu => by
      rw [Set.uIoc_of_le hab] at hu
      have hu_mem : u ∈ Icc a b := ⟨hu.1.le, hu.2⟩
      have hd : dist (h, u) (h₀, u) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_lt]
        constructor <;> linarith
      have := hδ (h, u) ⟨hh_mem, hu_mem⟩ (h₀, u) ⟨hh₀_mem, hu_mem⟩ hd
      rw [Real.dist_eq] at this
      exact (Real.norm_eq_abs _).le.trans this.le)
  rw [Real.norm_eq_abs] at hle
  have hba : |b - a| = b - a := abs_of_nonneg (sub_nonneg.mpr hab)
  rw [hba] at hle
  have hstrict : ε / L * (b - a) < ε := by
    have h1 : b - a < L := by dsimp [L]; linarith
    have h2 : ε / L * (b - a) < ε / L * L := mul_lt_mul_of_pos_left h1 (div_pos hε hL)
    rwa [div_mul_cancel₀ _ hL.ne'] at h2
  exact lt_of_le_of_lt hle hstrict

/-! ## Section 5: 2D Brunn-Minkowski Log-Concavity of `W(A, ·)` (Proved from Scratch) -/

/-- Convexity slice-length inequality: the vertical slice of `D_{(1-t)h₀ + t h₁}` at `(1-t)u₀ + t u₁`
is at least the convex combination of the slice lengths of `D_{h₀}` at `u₀` and `D_{h₁}` at `u₁`. -/
lemma gSlice_convex_comb {A h₀ h₁ t u₀ u₁ : ℝ} (hA : 0 < A)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu₀ : φ u₀ ≤ h₀) (hu₁ : φ u₁ ≤ h₁) :
    (1 - t) * gSlice ((h₀ - φ u₀) / A) + t * gSlice ((h₁ - φ u₁) / A) ≤
      gSlice ((((1 - t) * h₀ + t * h₁) - φ ((1 - t) * u₀ + t * u₁)) / A) := by
  let q₀ := (h₀ - φ u₀) / A
  let q₁ := (h₁ - φ u₁) / A
  let h := (1 - t) * h₀ + t * h₁
  let u := (1 - t) * u₀ + t * u₁
  let q := (h - φ u) / A
  have hq₀ : 0 ≤ q₀ := div_nonneg (sub_nonneg.mpr hu₀) hA.le
  have hq₁ : 0 ≤ q₁ := div_nonneg (sub_nonneg.mpr hu₁) hA.le
  have hφu : φ u ≤ (1 - t) * φ u₀ + t * φ u₁ := by
    have := φ_convex.2 (mem_univ u₀) (mem_univ u₁) (sub_nonneg.mpr ht1) ht0 (by ring)
    simpa [smul_eq_mul, u] using this
  have hq_ge : (1 - t) * q₀ + t * q₁ ≤ q := by
    have hrew : (1 - t) * q₀ + t * q₁ = ((1 - t) * (h₀ - φ u₀) + t * (h₁ - φ u₁)) / A := by
      dsimp [q₀, q₁]; ring
    rw [hrew]
    dsimp [q, h]
    rw [div_le_div_iff_of_pos_right hA]
    nlinarith
  have hq : 0 ≤ q := le_trans (by nlinarith) hq_ge
  have hv_pos : (1 - t) * φPosInv q₀ + t * φPosInv q₁ ≤ φPosInv q := by
    have hv_nonneg : 0 ≤ (1 - t) * φPosInv q₀ + t * φPosInv q₁ :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (φPosInv_nonneg _))
        (mul_nonneg ht0 (φPosInv_nonneg _))
    have hφv : φ ((1 - t) * φPosInv q₀ + t * φPosInv q₁) ≤ q := by
      have hc := φ_convex.2 (mem_univ (φPosInv q₀)) (mem_univ (φPosInv q₁))
        (sub_nonneg.mpr ht1) ht0 (by ring)
      simp only [smul_eq_mul, φ_φPosInv hq₀, φ_φPosInv hq₁] at hc
      exact hc.trans hq_ge
    exact ((φ_le_iff hq).mp hφv).2
  have hv_neg : φNegInv q ≤ (1 - t) * φNegInv q₀ + t * φNegInv q₁ := by
    have hφv : φ ((1 - t) * φNegInv q₀ + t * φNegInv q₁) ≤ q := by
      have hc := φ_convex.2 (mem_univ (φNegInv q₀)) (mem_univ (φNegInv q₁))
        (sub_nonneg.mpr ht1) ht0 (by ring)
      simp only [smul_eq_mul, φ_φNegInv hq₀, φ_φNegInv hq₁] at hc
      exact hc.trans hq_ge
    exact ((φ_le_iff hq).mp hφv).1
  unfold gSlice
  linarith

/-- Quantile map inverting the normalized horizontal cumulative area `F(u) = (1/W) ∫_a^u ψ(s) ds`. -/
lemma exists_quantile_map {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    let a := φNegInv h
    let b := φPosInv h
    let ψ : ℝ → ℝ := fun u => gSlice ((h - φ u) / A)
    let area := W A h
    ∃ u : ℝ → ℝ,
      (∀ p ∈ Ioo (0 : ℝ) 1, u p ∈ Ioo a b) ∧
      ContinuousOn u (Ioo 0 1) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1, HasDerivAt u (area / ψ (u p)) p) := by
  intro a b ψ area
  have harea : 0 < area := W_pos hA hh
  have hψcont : Continuous ψ :=
    continuous_gSlice.comp ((continuous_const.sub φ_continuous).div_const A)
  have hψpos : ∀ x ∈ Ioo a b, 0 < ψ x := by
    intro x hx
    exact gSlice_pos (div_pos (sub_pos.mpr ((φ_lt_iff hh).mpr hx)) hA)
  let F : ℝ → ℝ := fun x => (∫ s in a..x, ψ s) / area
  have hFderiv : ∀ x, HasDerivAt F (ψ x / area) x := by
    intro x
    exact (intervalIntegral.integral_hasDerivAt_right (hψcont.intervalIntegrable a x)
      (hψcont.stronglyMeasurableAtFilter volume (𝓝 x)) hψcont.continuousAt).div_const area
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hFderiv x).continuousAt)
  have hFa : F a = 0 := by simp [F]
  have hFb : F b = 1 := by
    change W A h / area = 1
    exact div_self harea.ne'
  have hFmono : StrictMonoOn F (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hFcont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hFderiv x).deriv]
    exact div_pos (hψpos x hx) harea
  have hEx : ∀ p ∈ Ioo (0 : ℝ) 1, ∃! x, x ∈ Ioo a b ∧ F x = p := by
    intro p hp
    have hab : a ≤ b := (φNegInv_neg hh).le.trans (φPosInv_pos hh).le
    have hp_mem : p ∈ Icc (F a) (F b) := ⟨by linarith [hFa, hp.1], by linarith [hFb, hp.2]⟩
    have ⟨x, hxIcc, hFx⟩ := intermediate_value_Icc hab hFcont.continuousOn hp_mem
    have hxIoo : x ∈ Ioo a b := by
      refine ⟨lt_of_le_of_ne hxIcc.1 ?_, lt_of_le_of_ne hxIcc.2 ?_⟩
      · intro hxa; rw [← hxa, hFa] at hFx; linarith [hp.1]
      · intro hxb; rw [hxb, hFb] at hFx; linarith [hp.2]
    refine ⟨x, ⟨hxIoo, hFx⟩, ?_⟩
    intro y ⟨hyIoo, hFy⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hFmono (Ioo_subset_Icc_self hyIoo) (Ioo_subset_Icc_self hxIoo) hlt).ne
        (hFy.trans hFx.symm)
    · exact (hFmono (Ioo_subset_Icc_self hxIoo) (Ioo_subset_Icc_self hyIoo) hgt).ne
        (hFx.trans hFy.symm)
  classical
  let u : ℝ → ℝ := fun p => if hp : p ∈ Ioo (0 : ℝ) 1 then (hEx p hp).choose else 0
  have hu_mem : ∀ p ∈ Ioo (0 : ℝ) 1, u p ∈ Ioo a b := by
    intro p hp
    simp only [u, hp, ↓reduceDIte]
    exact (hEx p hp).choose_spec.1.1
  have hu_F : ∀ p ∈ Ioo (0 : ℝ) 1, F (u p) = p := by
    intro p hp
    simp only [u, hp, ↓reduceDIte]
    exact (hEx p hp).choose_spec.1.2
  have hu_strictMono : StrictMonoOn u (Ioo 0 1) := by
    intro p hp q hq hpq
    by_contra h
    have hle : u q ≤ u p := not_lt.mp h
    have := hFmono.monotoneOn (Ioo_subset_Icc_self (hu_mem q hq))
      (Ioo_subset_Icc_self (hu_mem p hp)) hle
    rw [hu_F q hq, hu_F p hp] at this
    linarith
  have hu_contAt : ∀ p ∈ Ioo (0 : ℝ) 1, ContinuousAt u p := by
    intro p hp
    rw [Metric.continuousAt_iff]
    intro ε hε
    let x := u p
    have hx := hu_mem p hp
    let xL := max a (x - ε / 2)
    let xR := min b (x + ε / 2)
    have hxL_lt : xL < x := max_lt hx.1 (by linarith)
    have hxR_gt : x < xR := lt_min hx.2 (by linarith)
    have hxL_mem : xL ∈ Icc a b := ⟨le_max_left _ _, hxL_lt.le.trans hx.2.le⟩
    have hxR_mem : xR ∈ Icc a b := ⟨hx.1.le.trans hxR_gt.le, min_le_left _ _⟩
    have hFL : F xL < p := by
      have := hFmono hxL_mem (Ioo_subset_Icc_self hx) hxL_lt
      rwa [hu_F p hp] at this
    have hFR : p < F xR := by
      have := hFmono (Ioo_subset_Icc_self hx) hxR_mem hxR_gt
      rwa [hu_F p hp] at this
    let δ := min (min (p - 0) (1 - p)) (min (p - F xL) (F xR - p))
    have hδ : 0 < δ := lt_min (lt_min (by linarith [hp.1]) (by linarith [hp.2]))
      (lt_min (sub_pos.mpr hFL) (sub_pos.mpr hFR))
    refine ⟨δ, hδ, ?_⟩
    intro q hq
    rw [Real.dist_eq, abs_lt] at hq
    have hδ1 : δ ≤ p := (min_le_left _ _).trans (by simp)
    have hδ2 : δ ≤ 1 - p := (min_le_left _ _).trans (min_le_right _ _)
    have hδ3 : δ ≤ p - F xL := (min_le_right _ _).trans (min_le_left _ _)
    have hδ4 : δ ≤ F xR - p := (min_le_right _ _).trans (min_le_right _ _)
    have hq_mem : q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hqL : F xL < F (u q) := by rw [hu_F q hq_mem]; linarith
    have hqR : F (u q) < F xR := by rw [hu_F q hq_mem]; linarith
    have huqL : xL < u q := by
      by_contra h
      have := hFmono.monotoneOn (Ioo_subset_Icc_self (hu_mem q hq_mem)) hxL_mem (not_lt.mp h)
      linarith
    have huqR : u q < xR := by
      by_contra h
      have := hFmono.monotoneOn hxR_mem (Ioo_subset_Icc_self (hu_mem q hq_mem)) (not_lt.mp h)
      linarith
    have h1 : x - ε / 2 ≤ xL := le_max_right _ _
    have h2 : xR ≤ x + ε / 2 := min_le_right _ _
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨u, hu_mem, fun p hp => (hu_contAt p hp).continuousWithinAt, ?_⟩
  intro p hp
  have hd_ne : ψ (u p) / area ≠ 0 := (div_pos (hψpos (u p) (hu_mem p hp)) harea).ne'
  have hderiv := HasDerivAt.of_local_left_inverse (hu_contAt p hp) (hFderiv (u p)) hd_ne (by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
    exact hu_F q hq)
  simpa [inv_div] using hderiv

/-- Pointwise Cauchy-Schwarz inequality used in the 1D quantile-transport proof of 2D Brunn-Minkowski. -/
lemma cs_slice_prod {t ψ₀ ψ₁ A₀ A₁ : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp0 : 0 < ψ₀) (hp1 : 0 < ψ₁) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) :
    ((1 - t) * Real.sqrt A₀ + t * Real.sqrt A₁) ^ 2 ≤
      ((1 - t) * ψ₀ + t * ψ₁) * ((1 - t) * (A₀ / ψ₀) + t * (A₁ / ψ₁)) := by
  have hsq : 0 ≤ (Real.sqrt (ψ₀ * A₁ / ψ₁) - Real.sqrt (ψ₁ * A₀ / ψ₀)) ^ 2 := sq_nonneg _
  have h1 : (Real.sqrt (ψ₀ * A₁ / ψ₁)) ^ 2 = ψ₀ * A₁ / ψ₁ := Real.sq_sqrt (by positivity)
  have h2 : (Real.sqrt (ψ₁ * A₀ / ψ₀)) ^ 2 = ψ₁ * A₀ / ψ₀ := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (ψ₀ * A₁ / ψ₁) * Real.sqrt (ψ₁ * A₀ / ψ₀) = Real.sqrt A₀ * Real.sqrt A₁ := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hA₀.le]
    congr 1
    field_simp [hp0.ne', hp1.ne']
  have ham : 2 * (Real.sqrt A₀ * Real.sqrt A₁) ≤ ψ₀ * A₁ / ψ₁ + ψ₁ * A₀ / ψ₀ := by
    nlinarith only [hsq, h1, h2, h3]
  have hs0 : Real.sqrt A₀ ^ 2 = A₀ := Real.sq_sqrt hA₀.le
  have hs1 : Real.sqrt A₁ ^ 2 = A₁ := Real.sq_sqrt hA₁.le
  have hid : ((1 - t) * ψ₀ + t * ψ₁) * ((1 - t) * (A₀ / ψ₀) + t * (A₁ / ψ₁)) =
      (1 - t) ^ 2 * A₀ + t ^ 2 * A₁ + (1 - t) * t * (ψ₀ * A₁ / ψ₁ + ψ₁ * A₀ / ψ₀) := by
    field_simp [hp0.ne', hp1.ne']
    ring
  rw [hid]
  have h1mt : 0 ≤ (1 - t) * t := mul_nonneg (sub_nonneg.mpr ht1) ht0
  nlinarith only [ham, hs0, hs1, h1mt]

/-- 2D Brunn-Minkowski concavity of `√(W(A, ·))` on `(0, ∞)`, proved directly via quantile transport. -/
theorem sqrt_W_concaveOn {A : ℝ} (hA : 0 < A) :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (fun h => Real.sqrt (W A h)) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro h₀ hh₀ h₁ hh₁ α β hα hβ hαβ
  simp only [mem_Ioi] at hh₀ hh₁
  simp only [smul_eq_mul]
  rcases hα.eq_or_lt with rfl | hαpos
  · have : β = 1 := by linarith
    subst this
    simp
  rcases hβ.eq_or_lt with rfl | hβpos
  · have : α = 1 := by linarith
    subst this
    simp
  have hα_eq : α = 1 - β := by linarith
  subst hα_eq
  let t := β
  have ht0 : 0 < t := hβpos
  have ht1 : t < 1 := by linarith
  let h := (1 - t) * h₀ + t * h₁
  have hh : 0 < h := by nlinarith
  let A₀ := W A h₀
  let A₁ := W A h₁
  have hA₀ : 0 < A₀ := W_pos hA hh₀
  have hA₁ : 0 < A₁ := W_pos hA hh₁
  let ψ₀ : ℝ → ℝ := fun u => gSlice ((h₀ - φ u) / A)
  let ψ₁ : ℝ → ℝ := fun u => gSlice ((h₁ - φ u) / A)
  let ψ : ℝ → ℝ := fun u => gSlice ((h - φ u) / A)
  have hψcont : Continuous ψ :=
    continuous_gSlice.comp ((continuous_const.sub φ_continuous).div_const A)
  have hψ₀cont : Continuous ψ₀ :=
    continuous_gSlice.comp ((continuous_const.sub φ_continuous).div_const A)
  have hψ₁cont : Continuous ψ₁ :=
    continuous_gSlice.comp ((continuous_const.sub φ_continuous).div_const A)
  obtain ⟨u₀, hu₀_mem, hu₀_cont, hu₀_deriv⟩ := exists_quantile_map hA hh₀
  obtain ⟨u₁, hu₁_mem, hu₁_cont, hu₁_deriv⟩ := exists_quantile_map hA hh₁
  let C := ((1 - t) * Real.sqrt A₀ + t * Real.sqrt A₁) ^ 2
  have hCpos : 0 < C := sq_pos_of_pos (by positivity)
  have hbound : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), (1 - 2 * δ) * C ≤ W A h := by
    intro δ hδ
    let u : ℝ → ℝ := fun p => (1 - t) * u₀ p + t * u₁ p
    let u' : ℝ → ℝ := fun p => (1 - t) * (A₀ / ψ₀ (u₀ p)) + t * (A₁ / ψ₁ (u₁ p))
    have hsub : Icc δ (1 - δ) ⊆ Ioo (0 : ℝ) 1 := by
      intro p hp
      exact ⟨lt_of_lt_of_le hδ.1 hp.1, lt_of_le_of_lt hp.2 (by linarith [hδ.1])⟩
    have hu_deriv : ∀ p ∈ Set.uIcc δ (1 - δ), HasDerivAt u (u' p) p := by
      intro p hp
      rw [Set.uIcc_of_le (by linarith [hδ.2])] at hp
      have hp' := hsub hp
      exact ((hu₀_deriv p hp').const_mul (1 - t)).add ((hu₁_deriv p hp').const_mul t)
    have hψ₀_pos : ∀ p ∈ Icc δ (1 - δ), 0 < ψ₀ (u₀ p) := by
      intro p hp
      exact gSlice_pos (div_pos (sub_pos.mpr ((φ_lt_iff hh₀).mpr (hu₀_mem p (hsub hp)))) hA)
    have hψ₁_pos : ∀ p ∈ Icc δ (1 - δ), 0 < ψ₁ (u₁ p) := by
      intro p hp
      exact gSlice_pos (div_pos (sub_pos.mpr ((φ_lt_iff hh₁).mpr (hu₁_mem p (hsub hp)))) hA)
    have hu'_cont : ContinuousOn u' (Set.uIcc δ (1 - δ)) := by
      rw [Set.uIcc_of_le (by linarith [hδ.2])]
      have hc0 : ContinuousOn (fun p => ψ₀ (u₀ p)) (Icc δ (1 - δ)) :=
        hψ₀cont.comp_continuousOn (hu₀_cont.mono hsub)
      have hc1 : ContinuousOn (fun p => ψ₁ (u₁ p)) (Icc δ (1 - δ)) :=
        hψ₁cont.comp_continuousOn (hu₁_cont.mono hsub)
      exact (continuousOn_const.mul (continuousOn_const.div hc0 (fun p hp => (hψ₀_pos p hp).ne'))).add
        (continuousOn_const.mul (continuousOn_const.div hc1 (fun p hp => (hψ₁_pos p hp).ne')))
    have hcov := intervalIntegral.integral_comp_mul_deriv hu_deriv hu'_cont hψcont
    have hu_in_ab : ∀ p ∈ Icc δ (1 - δ), u p ∈ Icc (φNegInv h) (φPosInv h) := by
      intro p hp
      have hp' := hsub hp
      have hφ0 : φ (u₀ p) ≤ h₀ := ((φ_le_iff hh₀.le).mpr (Ioo_subset_Icc_self (hu₀_mem p hp')))
      have hφ1 : φ (u₁ p) ≤ h₁ := ((φ_le_iff hh₁.le).mpr (Ioo_subset_Icc_self (hu₁_mem p hp')))
      have hc := φ_convex.2 (mem_univ (u₀ p)) (mem_univ (u₁ p)) (sub_nonneg.mpr ht1.le) ht0.le (by ring)
      simp only [smul_eq_mul] at hc
      have hle : (1 - t) * φ (u₀ p) + t * φ (u₁ p) ≤ h := by
        dsimp only [h]
        nlinarith [hφ0, hφ1, ht0, ht1]
      exact (φ_le_iff hh.le).mp (hc.trans hle)
    have hu_mono : u δ ≤ u (1 - δ) := by
      have hu_cont : ContinuousOn u (Icc δ (1 - δ)) :=
        ((hu₀_cont.mono hsub).const_mul (1 - t)).add ((hu₁_cont.mono hsub).const_mul t)
      have hδle : δ ≤ 1 - δ := by linarith [hδ.2]
      have hm := monotoneOn_of_deriv_nonneg (f := u) (convex_Icc δ (1 - δ))
        hu_cont
        (fun p hp => (hu_deriv p (by rw [Set.uIcc_of_le hδle]; exact interior_subset hp)).differentiableAt.differentiableWithinAt)
        (fun p hp => by
          have hp' : p ∈ Icc δ (1 - δ) := interior_subset hp
          rw [(hu_deriv p (by rw [Set.uIcc_of_le hδle]; exact hp')).deriv]
          have := hψ₀_pos p hp'
          have := hψ₁_pos p hp'
          dsimp [u']
          positivity)
      exact hm ⟨le_rfl, hδle⟩ ⟨hδle, le_rfl⟩ hδle
    have hW_ge : ∫ s in u δ..u (1 - δ), ψ s ≤ W A h := by
      have ha := (hu_in_ab δ ⟨le_rfl, by linarith [hδ.2]⟩).1
      have hb := (hu_in_ab (1 - δ) ⟨by linarith [hδ.2], le_rfl⟩).2
      have s1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hψcont.intervalIntegrable (φNegInv h) (u δ))
        (hψcont.intervalIntegrable (u δ) (u (1 - δ)))
      have s2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hψcont.intervalIntegrable (φNegInv h) (u (1 - δ)))
        (hψcont.intervalIntegrable (u (1 - δ)) (φPosInv h))
      have hL : 0 ≤ ∫ s in φNegInv h..u δ, ψ s :=
        intervalIntegral.integral_nonneg ha (fun s _ => gSlice_nonneg _)
      have hR : 0 ≤ ∫ s in u (1 - δ)..φPosInv h, ψ s :=
        intervalIntegral.integral_nonneg hb (fun s _ => gSlice_nonneg _)
      change _ ≤ ∫ s in φNegInv h..φPosInv h, ψ s
      linarith
    have hpt : ∀ p ∈ Icc δ (1 - δ), C ≤ (ψ ∘ u) p * u' p := by
      intro p hp
      have hp' := hsub hp
      have hφ0 : φ (u₀ p) ≤ h₀ := (φ_le_iff hh₀.le).mpr (Ioo_subset_Icc_self (hu₀_mem p hp'))
      have hφ1 : φ (u₁ p) ≤ h₁ := (φ_le_iff hh₁.le).mpr (Ioo_subset_Icc_self (hu₁_mem p hp'))
      have hslice : (1 - t) * ψ₀ (u₀ p) + t * ψ₁ (u₁ p) ≤ ψ (u p) :=
        gSlice_convex_comb hA ht0.le ht1.le hφ0 hφ1
      have hp0 := hψ₀_pos p hp
      have hp1 := hψ₁_pos p hp
      have hu'_pos : 0 ≤ u' p := by dsimp [u']; positivity
      have hstep1 : ((1 - t) * ψ₀ (u₀ p) + t * ψ₁ (u₁ p)) * u' p ≤ ψ (u p) * u' p :=
        mul_le_mul_of_nonneg_right hslice hu'_pos
      have hcs : C ≤ ((1 - t) * ψ₀ (u₀ p) + t * ψ₁ (u₁ p)) * u' p :=
        cs_slice_prod ht0.le ht1.le hp0 hp1 hA₀ hA₁
      exact hcs.trans hstep1
    have hδle : δ ≤ 1 - δ := by linarith [hδ.2]
    have hcont_prod : ContinuousOn (fun p => (ψ ∘ u) p * u' p) (Icc δ (1 - δ)) := by
      have hcu : ContinuousOn u (Icc δ (1 - δ)) :=
        ((hu₀_cont.mono hsub).const_mul (1 - t)).add ((hu₁_cont.mono hsub).const_mul t)
      have hcu' : ContinuousOn u' (Icc δ (1 - δ)) := by
        simpa [Set.uIcc_of_le hδle] using hu'_cont
      exact (hψcont.comp_continuousOn hcu).mul hcu'
    have hint := intervalIntegral.integral_mono_on (μ := volume) hδle
      (f := fun _ => C) (g := fun p => (ψ ∘ u) p * u' p)
      intervalIntegrable_const
      (hcont_prod.intervalIntegrable_of_Icc hδle)
      hpt
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hint
    have hlen : 1 - δ - δ = 1 - 2 * δ := by ring
    rw [hlen, hcov] at hint
    exact hint.trans hW_ge
  have hW_ge_C : C ≤ W A h := by
    by_contra hlt
    push Not at hlt
    let δ := min (1 / 4 : ℝ) ((C - W A h) / (4 * C))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity))
    have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hδ2 : δ ≤ (C - W A h) / (4 * C) := min_le_right _ _
    have h1 := hbound δ ⟨hδ0, hδ1⟩
    have h2 : 4 * C * δ ≤ C - W A h := by
      have h3 := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp hδ2
      linarith only [h3]
    nlinarith only [h1, h2, hCpos, hδ0]
  have hsqrt := Real.sqrt_le_sqrt hW_ge_C
  rwa [Real.sqrt_sq (by positivity)] at hsqrt

/-- Elementary log-concavity of `W(A, ·)` on `(0, ∞)` deduced directly from `sqrt_W_concaveOn`. -/
theorem log_W_concaveOn {A : ℝ} (hA : 0 < A) :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (fun h => Real.log (W A h)) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro h₀ hh₀ h₁ hh₁ a b ha hb hab
  simp only [mem_Ioi] at hh₀ hh₁
  simp only [smul_eq_mul]
  have hA₀ : 0 < W A h₀ := W_pos hA hh₀
  have hA₁ : 0 < W A h₁ := W_pos hA hh₁
  have hAh : 0 < W A (a * h₀ + b * h₁) := W_pos hA (by
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith)
  have hbm := sqrt_W_concaveOn hA |>.2 hh₀ hh₁ ha hb hab
  simp only [smul_eq_mul] at hbm
  let s₀ := Real.sqrt (W A h₀)
  let s₁ := Real.sqrt (W A h₁)
  let m := a * s₀ + b * s₁
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr hA₀
  have hs₁ : 0 < s₁ := Real.sqrt_pos.mpr hA₁
  have hm : 0 < m := by
    dsimp [m]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith
  -- Direct 3-line concavity of log via log x ≤ x - 1
  have hl0 : Real.log (s₀ / m) ≤ s₀ / m - 1 := Real.log_le_sub_one_of_pos (div_pos hs₀ hm)
  have hl1 : Real.log (s₁ / m) ≤ s₁ / m - 1 := Real.log_le_sub_one_of_pos (div_pos hs₁ hm)
  rw [Real.log_div hs₀.ne' hm.ne'] at hl0
  rw [Real.log_div hs₁.ne' hm.ne'] at hl1
  have hlog_m : a * Real.log s₀ + b * Real.log s₁ ≤ Real.log m := by
    have hsum : a * (Real.log s₀ - Real.log m) + b * (Real.log s₁ - Real.log m) ≤
        a * (s₀ / m - 1) + b * (s₁ / m - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left hl0 ha) (mul_le_mul_of_nonneg_left hl1 hb)
    have hlhs : a * (Real.log s₀ - Real.log m) + b * (Real.log s₁ - Real.log m) =
        a * Real.log s₀ + b * Real.log s₁ - Real.log m := by
      linear_combination -(Real.log m) * hab
    have hrhs : a * (s₀ / m - 1) + b * (s₁ / m - 1) = 0 := by
      have hm_eq : a * s₀ + b * s₁ = m := rfl
      field_simp [hm.ne']
      linear_combination hm_eq - m * hab
    linarith
  have hlog_bm : Real.log m ≤ Real.log (Real.sqrt (W A (a * h₀ + b * h₁))) :=
    Real.log_le_log hm hbm
  have h2_0 : Real.log (W A h₀) = 2 * Real.log s₀ := by
    dsimp [s₀]
    rw [Real.log_sqrt hA₀.le]
    ring
  have h2_1 : Real.log (W A h₁) = 2 * Real.log s₁ := by
    dsimp [s₁]
    rw [Real.log_sqrt hA₁.le]
    ring
  have h2_h : Real.log (W A (a * h₀ + b * h₁)) = 2 * Real.log (Real.sqrt (W A (a * h₀ + b * h₁))) := by
    rw [Real.log_sqrt hAh.le]
    ring
  rw [h2_0, h2_1, h2_h]
  linarith only [hlog_m, hlog_bm]

/-! ## Section 6: Exact Convolution Identity, Ratio Monotonicity, Asymptotics, and Periodic-Orbit Selection -/

/-- Exact exponential convolution identity:
`I_area(A, h) = W(A, h) + (1 / A) * ∫ r in 0..h, e^(r / A) * W(A, h - r)`. -/
theorem I_area_eq_W_add_conv {A h : ℝ} (hA : 0 < A) (hh : 0 ≤ h) :
    I_area A h = W A h + (1 / A) * ∫ r in (0 : ℝ)..h, Real.exp (r / A) * W A (h - r) := by
  let a := φNegInv h
  let b := φPosInv h
  have hab : a ≤ b := (φNegInv_nonpos h).trans (φPosInv_nonneg h)
  -- For every u, fSlice ((h - φ u)/A) - gSlice ((h - φ u)/A)
  -- equals (1/A) ∫ r in 0..h, exp (r/A) * gSlice ((h - r - φ u)/A).
  have hpoint : ∀ u : ℝ,
      fSlice ((h - φ u) / A) - gSlice ((h - φ u) / A) =
        (1 / A) * ∫ r in (0 : ℝ)..h, Real.exp (r / A) * gSlice ((h - r - φ u) / A) := by
    intro u
    by_cases hu : φ u ≤ h
    · let q := (h - φ u) / A
      have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hu) hA.le
      have hconv := fSlice_eq_gSlice_add_conv hq
      have hzero_tail : ∫ r in (h - φ u)..h, Real.exp (r / A) * gSlice ((h - r - φ u) / A) = 0 := by
        refine integral_eq_zero_of_forall_eq_zero (fun r hr => ?_)
        rw [Set.uIcc_of_le (by linarith [φ_nonneg u])] at hr
        have hle : (h - r - φ u) / A ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [hr.1]) hA.le
        simp [gSlice_of_nonpos hle]
      have hcont_r : Continuous (fun r => Real.exp (r / A) * gSlice ((h - r - φ u) / A)) :=
        (Real.continuous_exp.comp (continuous_id.div_const A)).mul
          (continuous_gSlice.comp (((continuous_const.sub continuous_id).sub continuous_const).div_const A))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_r.intervalIntegrable 0 (h - φ u))
        (hcont_r.intervalIntegrable (h - φ u) h)
      rw [hzero_tail, add_zero] at hsplit
      rw [← hsplit]
      -- Substitute r = A * s in ∫ r in 0..(h - φ u)
      have hsub := intervalIntegral.integral_comp_mul_left
        (f := fun r => Real.exp (r / A) * gSlice ((h - r - φ u) / A)) (a := (0 : ℝ)) (b := q)
        (c := A) hA.ne'
      have hAq : A * q = h - φ u := mul_div_cancel₀ _ hA.ne'
      rw [mul_zero, hAq] at hsub
      have hEq : (1 / A) * ∫ r in (0 : ℝ)..(h - φ u), Real.exp (r / A) * gSlice ((h - r - φ u) / A) =
          ∫ s in (0 : ℝ)..q, Real.exp s * gSlice (q - s) := by
        rw [← one_div, smul_eq_mul] at hsub
        rw [← hsub]
        refine intervalIntegral.integral_congr (fun s _ => ?_)
        have h1 : A * s / A = s := mul_div_cancel_left₀ s hA.ne'
        have h2 : (h - A * s - φ u) / A = q - s := by
          dsimp [q]
          field_simp [hA.ne']
          ring
        rw [h1, h2]
      rw [hEq]
      linarith
    · push Not at hu
      have hq : (h - φ u) / A ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hA.le
      rw [fSlice_of_nonpos hq, gSlice_of_nonpos hq, sub_self]
      symm
      rw [mul_eq_zero]
      right
      refine integral_eq_zero_of_forall_eq_zero (fun r hr => ?_)
      rw [Set.uIcc_of_le hh] at hr
      have hle : (h - r - φ u) / A ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hr.1]) hA.le
      simp [gSlice_of_nonpos hle]
  -- Integrate hpoint over u ∈ [a, b] and swap integrals on the fixed rectangle Ioc a b × Ioc 0 h
  have hcf : Continuous (fun u => fSlice ((h - φ u) / A)) :=
    continuous_fSlice.comp ((continuous_const.sub φ_continuous).div_const A)
  have hcg : Continuous (fun u => gSlice ((h - φ u) / A)) :=
    continuous_gSlice.comp ((continuous_const.sub φ_continuous).div_const A)
  have hsub_int : I_area A h - W A h =
      (1 / A) * ∫ u in a..b, ∫ r in (0 : ℝ)..h, Real.exp (r / A) * gSlice ((h - r - φ u) / A) := by
    unfold I_area W
    rw [← intervalIntegral.integral_sub (hcf.intervalIntegrable a b) (hcg.intervalIntegrable a b)]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun u _ => hpoint u)
  -- Swap ∫ u in a..b and ∫ r in 0..h using MeasureTheory.integral_integral_swap
  let F : ℝ × ℝ → ℝ := fun p => Real.exp (p.2 / A) * gSlice ((h - p.2 - φ p.1) / A)
  have hFcont : Continuous F :=
    (Real.continuous_exp.comp (continuous_snd.div_const A)).mul
      (continuous_gSlice.comp (((continuous_const.sub continuous_snd).sub
        (φ_continuous.comp continuous_fst)).div_const A))
  have hK : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) h) := isCompact_Icc.prod isCompact_Icc
  have hFint : Integrable (Function.uncurry (fun u r => F (u, r)))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (0 : ℝ) h))) := by
    rw [Measure.prod_restrict]
    have hsub_set : Ioc a b ×ˢ Ioc (0 : ℝ) h ⊆ Icc a b ×ˢ Icc (0 : ℝ) h :=
      prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    exact (hFcont.continuousOn.integrableOn_compact hK).mono_set hsub_set
  have hswap : (∫ u in a..b, ∫ r in (0 : ℝ)..h, F (u, r)) =
      ∫ r in (0 : ℝ)..h, ∫ u in a..b, F (u, r) := by
    simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hh]
    exact MeasureTheory.integral_integral_swap hFint
  have hinner : ∀ r ∈ Set.uIcc (0 : ℝ) h,
      (∫ u in a..b, F (u, r)) = Real.exp (r / A) * W A (h - r) := by
    intro r hr
    rw [Set.uIcc_of_le hh] at hr
    dsimp [F]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hhr : 0 ≤ h - r := sub_nonneg.mpr hr.2
    have hle : h - r ≤ h := sub_le_self h hr.1
    exact (W_eq_integral_of_bounds hA hhr (φNegInv_anti hle) (φPosInv_mono hle)).symm
  have hcongr := intervalIntegral.integral_congr (μ := volume) hinner
  have hfinal : I_area A h - W A h = (1 / A) * ∫ r in (0 : ℝ)..h, Real.exp (r / A) * W A (h - r) := by
    rw [hsub_int, hswap, hcongr]
  linarith only [hfinal]

lemma I_area_pos {A h : ℝ} (hA : 0 < A) (hh : 0 < h) : 0 < I_area A h := by
  rw [I_area_eq_W_add_conv hA hh.le]
  have hW : 0 < W A h := W_pos hA hh
  have hconv : 0 ≤ (1 / A) * ∫ r in (0 : ℝ)..h, Real.exp (r / A) * W A (h - r) :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hh.le (fun r _ => mul_nonneg (Real.exp_pos _).le (W_nonneg _)))
  linarith

lemma continuousOn_I_area {A : ℝ} (hA : 0 < A) : ContinuousOn (I_area A) (Ici 0) := by
  have hconv_cont : Continuous (fun h => ∫ r in (0 : ℝ)..h, Real.exp (r / A) * W A (h - r)) := by
    -- Rewrite via s = h - r: e^(h/A) * ∫ s in 0..h, e^(-s/A) * W A s
    have heq : ∀ h, (∫ r in (0 : ℝ)..h, Real.exp (r / A) * W A (h - r)) =
        Real.exp (h / A) * ∫ s in (0 : ℝ)..h, Real.exp (-s / A) * W A s := by
      intro h
      rw [← intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (f := fun s => Real.exp (h / A) * (Real.exp (-s / A) * W A s)) h (a := (0 : ℝ)) (b := h)
      simp only [sub_zero, sub_self] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr (fun r _ => ?_)
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      field_simp [hA.ne']
      ring
    simp_rw [heq]
    have hg : Continuous (fun s => Real.exp (-s / A) * W A s) :=
      (Real.continuous_exp.comp (continuous_neg.div_const A)).mul (continuous_W hA)
    exact (Real.continuous_exp.comp (continuous_id.div_const A)).mul
      (intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0)
  have hfull : Continuous (fun h => W A h + (1 / A) * ∫ r in (0 : ℝ)..h, Real.exp (r / A) * W A (h - r)) :=
    (continuous_W hA).add (continuous_const.mul hconv_cont)
  exact hfull.continuousOn.congr (fun h hh => I_area_eq_W_add_conv hA hh)

/-- Log-concavity compares the same backward displacement at two energy levels. -/
lemma relative_shift {U : ℝ → ℝ} (hU : ∀ s > 0, 0 < U s)
    (hlog : ConcaveOn ℝ (Ioi (0 : ℝ)) (fun s => Real.log (U s)))
    {s t r : ℝ} (hst : s < t) (hr : 0 ≤ r) (hrs : r < s) :
    U (s - r) / U s ≤ U (t - r) / U t := by
  let d := t - (s - r)
  let a := (t - s) / d
  let b := r / d
  have hd : 0 < d := by dsimp [d]; linarith
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hst.le) hd.le
  have hb : 0 ≤ b := div_nonneg hr hd.le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hd.ne']; dsimp [d]; ring
  have hs' : s - r ∈ Ioi (0 : ℝ) := sub_pos.mpr hrs
  have ht' : t ∈ Ioi (0 : ℝ) := by change 0 < t; linarith
  have e₁ : a * (s - r) + b * t = s := by
    dsimp [a, b]; field_simp [hd.ne']; dsimp [d]; ring
  have e₂ : b * (s - r) + a * t = t - r := by
    dsimp [a, b]; field_simp [hd.ne']; dsimp [d]; ring
  have h₁ := hlog.2 hs' ht' ha hb hab
  have h₂ := hlog.2 hs' ht' hb ha (add_comm a b ▸ hab)
  simp only [smul_eq_mul, e₁, e₂] at h₁ h₂
  have hsum : Real.log (U (s - r)) + Real.log (U t) ≤
      Real.log (U (t - r)) + Real.log (U s) := by
    linear_combination (norm := (ring_nf; rfl)) h₁ + h₂ -
      (Real.log (U (s - r)) + Real.log (U t)) * hab
  have htpos := hU t ht'
  have hspos := hU s (by linarith)
  have hu := hU (s - r) hs'
  have hv := hU (t - r) (by linarith)
  apply (div_le_div_iff₀ hspos htpos).mpr
  apply (Real.log_le_log_iff (mul_pos hu htpos) (mul_pos hv hspos)).mp
  simpa [Real.log_mul hu.ne' htpos.ne', Real.log_mul hv.ne' hspos.ne'] using hsum

/-- Normalized exponential convolution kernel `e^(r/A) * W(A, h-r) / W(A, h)`. -/
noncomputable def normKernel (A h r : ℝ) : ℝ :=
  Real.exp (r / A) * (W A (h - r) / W A h)

lemma normalized_convolution_strictMono {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (fun h => ∫ r in (0 : ℝ)..h, normKernel A h r) (Ioi 0) := by
  intro s hs t ht hst
  simp only [mem_Ioi] at hs ht
  have cont : ∀ h, Continuous (normKernel A h) := fun h =>
    (Real.continuous_exp.comp (continuous_id.div_const A)).mul
      (((continuous_W hA).comp (continuous_const.sub continuous_id)).div_const (W A h))
  have pos : ∀ {h r}, 0 < h → r < h → 0 < normKernel A h r := fun hp hr =>
    mul_pos (Real.exp_pos _) (div_pos (W_pos hA (sub_pos.mpr hr)) (W_pos hA hp))
  have same := intervalIntegral.integral_mono_on (μ := volume) hs.le
    ((cont s).intervalIntegrable 0 s) ((cont t).intervalIntegrable 0 s) (fun r hr => by
      rcases hr.2.lt_or_eq with h | rfl
      · exact mul_le_mul_of_nonneg_left
          (relative_shift (fun x hx => W_pos hA hx) (log_W_concaveOn hA) hst hr.1 h)
          (Real.exp_pos _).le
      · simpa [normKernel, W_of_nonpos A le_rfl] using (pos ht hst).le)
  have tail : 0 < ∫ r in s..t, normKernel A t r := by
    apply intervalIntegral.integral_pos hst (cont t).continuousOn
    · intro r hr
      rcases hr.2.lt_or_eq with h | rfl
      · exact (pos ht h).le
      · simp [normKernel, W_of_nonpos A le_rfl]
    · exact ⟨s, ⟨le_rfl, hst.le⟩, pos ht hst⟩
  have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((cont t).intervalIntegrable 0 s) ((cont t).intervalIntegrable s t)
  linarith

/-- Moment ratio `R(A, h) = J(h) / I(h) = (A * W(A, h)) / I_area(A, h)`. -/
noncomputable def R (A h : ℝ) : ℝ :=
  A * W A h / I_area A h

lemma I_area_div_W {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    I_area A h / W A h = 1 + (1 / A) * ∫ r in (0 : ℝ)..h, normKernel A h r := by
  have hW : W A h ≠ 0 := (W_pos hA hh).ne'
  rw [I_area_eq_W_add_conv hA hh.le, add_div, div_self hW]
  congr 1
  rw [mul_div_assoc, ← intervalIntegral.integral_div]
  congr 1
  refine intervalIntegral.integral_congr (fun r _ => ?_)
  dsimp [normKernel]
  ring

/-- `R(A, h) = A * W(A, h) / I_area(A, h)` is strictly decreasing on `(0, ∞)`. -/
theorem R_strictAntiOn {A : ℝ} (hA : 0 < A) : StrictAntiOn (R A) (Ioi 0) := by
  intro s hs t ht hst
  simp only [mem_Ioi] at hs ht
  have hconv := normalized_convolution_strictMono hA hs ht hst
  have hIW_lt : I_area A s / W A s < I_area A t / W A t := by
    rw [I_area_div_W hA hs, I_area_div_W hA ht]
    have hinv : 0 < 1 / A := by positivity
    nlinarith
  have hWs : 0 < W A s := W_pos hA hs
  have hWt : 0 < W A t := W_pos hA ht
  have hIs : 0 < I_area A s := I_area_pos hA hs
  have hIt : 0 < I_area A t := I_area_pos hA ht
  have hinv_lt : W A t / I_area A t < W A s / I_area A s := by
    rw [div_lt_div_iff₀ hIt hIs]
    rw [div_lt_div_iff₀ hWs hWt] at hIW_lt
    nlinarith
  unfold R
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_lt_mul_of_pos_left hinv_lt hA

lemma R_continuousOn {A : ℝ} (hA : 0 < A) : ContinuousOn (R A) (Ioi 0) := by
  unfold R
  exact (continuousOn_const.mul (continuous_W hA).continuousOn).div
    ((continuousOn_I_area hA).mono Ioi_subset_Ici_self) (fun h hh => (I_area_pos hA hh).ne')

/-- Small-amplitude limit: `R(A, h) → A` as `h ↓ 0`. -/
theorem R_tendsto_zero_right {A : ℝ} (hA : 0 < A) :
    Tendsto (R A) (𝓝[>] 0) (𝓝 A) := by
  have hRatio : Tendsto (fun h => I_area A h / W A h) (𝓝[>] 0) (𝓝 1) := by
    have hupper : Tendsto (fun h => 1 + (1 / A) * (h * Real.exp (h / A))) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun h => 1 + (1 / A) * (h * Real.exp (h / A))) := by fun_prop
      have h0 : Tendsto (fun h => 1 + (1 / A) * (h * Real.exp (h / A))) (𝓝[>] (0 : ℝ))
          (𝓝 (1 + (1 / A) * (0 * Real.exp (0 / A)))) :=
        hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simp only [mem_Ioi] at hh
      rw [I_area_div_W hA hh]
      have h0 : 0 ≤ ∫ r in (0 : ℝ)..h, normKernel A h r :=
        intervalIntegral.integral_nonneg hh.le (fun r _ =>
          mul_nonneg (Real.exp_pos _).le (div_nonneg (W_nonneg _) (W_pos hA hh).le))
      nlinarith [div_pos one_pos hA]
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simp only [mem_Ioi] at hh
      rw [I_area_div_W hA hh]
      have hcont : Continuous (normKernel A h) :=
        (Real.continuous_exp.comp (continuous_id.div_const A)).mul
          (((continuous_W hA).comp (continuous_const.sub continuous_id)).div_const (W A h))
      have hle : ∫ r in (0 : ℝ)..h, normKernel A h r ≤ h * Real.exp (h / A) := by
        have hm := intervalIntegral.integral_mono_on (μ := volume) hh.le
          (hcont.intervalIntegrable 0 h) intervalIntegrable_const
          (f := normKernel A h) (g := fun _ => Real.exp (h / A)) (fun r hr => by
            dsimp [normKernel]
            have hw : W A (h - r) / W A h ≤ 1 :=
              (div_le_one (W_pos hA hh)).mpr (W_mono hA (by linarith [hr.1]))
            have he : Real.exp (r / A) ≤ Real.exp (h / A) :=
              Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hr.2 hA.le)
            calc Real.exp (r / A) * (W A (h - r) / W A h)
                ≤ Real.exp (r / A) * 1 := mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le
              _ = Real.exp (r / A) := mul_one _
              _ ≤ Real.exp (h / A) := he)
        simpa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using hm
      have hinv : 0 ≤ 1 / A := by positivity
      nlinarith
  have hAdiv : Tendsto (fun h => A / (I_area A h / W A h)) (𝓝[>] 0) (𝓝 (A / 1)) :=
    tendsto_const_nhds.div hRatio one_ne_zero
  rw [div_one] at hAdiv
  refine hAdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [mem_Ioi] at hh
  unfold R
  field_simp [(W_pos hA hh).ne', (I_area_pos hA hh).ne']

/-- Polynomial upper bound `W(A, h) ≤ (3 + 2h) * (3 + 2h / A)` for `h ≥ 0`. -/
lemma W_le_poly {A h : ℝ} (hA : 0 < A) (hh : 0 ≤ h) :
    W A h ≤ (3 + 2 * h) * (3 + 2 * h / A) := by
  have hsqrt_le : ∀ s ≥ 0, Real.sqrt (2 * s) ≤ 1 + s := by
    intro s hs
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [sq_nonneg (s - 1)]
  have hlen : φPosInv h - φNegInv h ≤ 3 + 2 * h := by
    have h1 := (φPosInv_le_sqrt hh).trans (hsqrt_le h hh)
    have h2 := neg_sub_one_le_φNegInv hh
    linarith
  have hslice_le : ∀ u, gSlice ((h - φ u) / A) ≤ 3 + 2 * h / A := by
    intro u
    by_cases hu : φ u ≤ h
    · let q := (h - φ u) / A
      have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hu) hA.le
      have hqle : q ≤ h / A := div_le_div_of_nonneg_right (by linarith [φ_nonneg u]) hA.le
      have h1 := (φPosInv_le_sqrt hq0).trans (hsqrt_le q hq0)
      have h2 := neg_sub_one_le_φNegInv hq0
      dsimp only [q] at h1 h2 hqle
      have h2q : 2 * ((h - φ u) / A) ≤ 2 * h / A := by
        rw [show 2 * h / A = 2 * (h / A) by ring]
        linarith
      unfold gSlice
      linarith
    · rw [gSlice_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hA.le)]
      positivity
  unfold W
  have hcont : Continuous (fun u => gSlice ((h - φ u) / A)) :=
    continuous_gSlice.comp ((continuous_const.sub φ_continuous).div_const A)
  have hm := intervalIntegral.integral_mono_on (μ := volume) ((φNegInv_nonpos h).trans (φPosInv_nonneg h))
    (hcont.intervalIntegrable _ _) intervalIntegrable_const (fun u _ => hslice_le u)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hnonneg : 0 ≤ 3 + 2 * h / A := by positivity
  exact hm.trans (mul_le_mul_of_nonneg_right hlen hnonneg)

/-- Exponential lower bound `I_area(A, h) ≥ (1 / A) * W(A, 1) * e^((h - 2) / A)` for `h ≥ 2`. -/
lemma I_area_ge_exp {A h : ℝ} (hA : 0 < A) (hh : 2 ≤ h) :
    (1 / A) * W A 1 * Real.exp ((h - 2) / A) ≤ I_area A h := by
  have hh0 : 0 ≤ h := by linarith
  rw [I_area_eq_W_add_conv hA hh0]
  have hc : Continuous (fun r => Real.exp (r / A) * W A (h - r)) :=
    (Real.continuous_exp.comp (continuous_id.div_const A)).mul
      ((continuous_W hA).comp (continuous_const.sub continuous_id))
  have s1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (h - 2)) (hc.intervalIntegrable (h - 2) (h - 1))
  have s2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (h - 1)) (hc.intervalIntegrable (h - 1) h)
  have h1 : 0 ≤ ∫ r in (0 : ℝ)..(h - 2), Real.exp (r / A) * W A (h - r) :=
    intervalIntegral.integral_nonneg (by linarith) (fun r _ => mul_nonneg (Real.exp_pos _).le (W_nonneg _))
  have h3 : 0 ≤ ∫ r in (h - 1)..h, Real.exp (r / A) * W A (h - r) :=
    intervalIntegral.integral_nonneg (by linarith) (fun r _ => mul_nonneg (Real.exp_pos _).le (W_nonneg _))
  have hmid : W A 1 * Real.exp ((h - 2) / A) ≤
      ∫ r in (h - 2)..(h - 1), Real.exp (r / A) * W A (h - r) := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      intervalIntegrable_const (hc.intervalIntegrable (h - 2) (h - 1))
      (f := fun _ => W A 1 * Real.exp ((h - 2) / A)) (fun r hr => by
        have he : Real.exp ((h - 2) / A) ≤ Real.exp (r / A) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hr.1 hA.le)
        have hw : W A 1 ≤ W A (h - r) := W_mono hA (by linarith [hr.2])
        rw [mul_comm (Real.exp (r / A))]
        exact mul_le_mul hw he (Real.exp_pos _).le (W_nonneg _))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hlen : h - 1 - (h - 2) = 1 := by ring
    rw [hlen, one_mul] at hm
    exact hm
  have hW0 : 0 ≤ W A h := W_nonneg h
  have hAinv : 0 ≤ 1 / A := by positivity
  nlinarith

/-- Large-amplitude limit: `R(A, h) → 0` as `h → ∞`. -/
theorem R_tendsto_atTop {A : ℝ} (hA : 0 < A) :
    Tendsto (R A) atTop (𝓝 0) := by
  have hW1 : 0 < W A 1 := W_pos hA one_pos
  -- Upper bound for h ≥ 2: R(A, h) ≤ C * ((3 + 2h)*(3 + 2h/A)) / exp((h-2)/A)
  -- Since exp(u) ≥ u^3 / 6 for u ≥ 0, (3 + 2h)*(3 + 2h/A) / exp((h-2)/A) → 0.
  have hpoly_exp : Tendsto (fun h : ℝ => A * ((3 + 2 * h) * (3 + 2 * h / A)) /
      ((1 / A) * W A 1 * Real.exp ((h - 2) / A))) atTop (𝓝 0) := by
    have ht : Tendsto (fun h : ℝ => (h - 2) / A) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hA
    -- Use Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h0 : Tendsto (fun u : ℝ => u ^ 2 * Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h0' : Tendsto (fun h : ℝ => ((h - 2) / A) ^ 2 * Real.exp (-((h - 2) / A))) atTop (𝓝 0) :=
      h0.comp ht
    -- For h ≥ max 2 (2 + A), 3 + 2h ≤ (7 + 2A) * ((h-2)/A) ... even simpler:
    -- use n = 3 so (u^3 / 6) ≤ exp u, hence ratio ≤ C / (h - 2) → 0!
    let K := 6 * A ^ 5 * (30 + 60 / A) / W A 1
    have hinv : Tendsto (fun h : ℝ => K / (h - 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with h hh
      have h1 : 0 ≤ 3 + 2 * h := by linarith
      have h2 : 0 ≤ 3 + 2 * h / A := by positivity
      positivity
    · filter_upwards [eventually_ge_atTop (max 3 (2 + A))] with h hh
      have hh3 : 3 ≤ h := le_trans (le_max_left _ _) hh
      have hhA : 2 + A ≤ h := le_trans (le_max_right _ _) hh
      have hu : 1 ≤ (h - 2) / A := (one_le_div hA).mpr (by linarith)
      have hu0 : 0 ≤ (h - 2) / A := by linarith
      have hexp : ((h - 2) / A) ^ 3 / 6 ≤ Real.exp ((h - 2) / A) := by
        have hs := Real.sum_le_exp_of_nonneg hu0 4
        simp [Finset.sum_range_succ, Nat.factorial] at hs
        have hsq : 0 ≤ ((h - 2) / A) ^ 2 / 2 := by positivity
        linarith
      have hden_pos : 0 < (1 / A) * W A 1 * Real.exp ((h - 2) / A) := by positivity
      have hhm2 : 1 ≤ h - 2 := by linarith
      have hb1 : 3 + 2 * h ≤ 9 * (h - 2) := by linarith
      have hb2 : 3 + 2 * h / A ≤ (3 + 6 / A) * (h - 2) := by
        have h1 : 2 * h / A ≤ (6 / A) * (h - 2) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by linarith) hA.le
        linarith
      have hnum : A * ((3 + 2 * h) * (3 + 2 * h / A)) ≤
          A * (9 * (3 + 6 / A)) * (h - 2) ^ 2 := by
        have hm := mul_le_mul hb1 hb2 (by positivity) (by positivity)
        have hprod : A * ((3 + 2 * h) * (3 + 2 * h / A)) ≤
            A * (9 * (h - 2) * ((3 + 6 / A) * (h - 2))) :=
          mul_le_mul_of_nonneg_left hm hA.le
        linarith
      have hden_ge : W A 1 * (h - 2) ^ 3 / (6 * A ^ 4) ≤
          (1 / A) * W A 1 * Real.exp ((h - 2) / A) := by
        have h1 : (1 / A) * W A 1 * (((h - 2) / A) ^ 3 / 6) ≤
            (1 / A) * W A 1 * Real.exp ((h - 2) / A) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        have heq : (1 / A) * W A 1 * (((h - 2) / A) ^ 3 / 6) =
            W A 1 * (h - 2) ^ 3 / (6 * A ^ 4) := by
          field_simp [hA.ne']
        linarith
      have hlow_pos : 0 < W A 1 * (h - 2) ^ 3 / (6 * A ^ 4) := by positivity
      have hstep : A * ((3 + 2 * h) * (3 + 2 * h / A)) /
          ((1 / A) * W A 1 * Real.exp ((h - 2) / A)) ≤
          (A * (9 * (3 + 6 / A)) * (h - 2) ^ 2) / (W A 1 * (h - 2) ^ 3 / (6 * A ^ 4)) := by
        exact div_le_div₀ (by positivity) hnum hlow_pos hden_ge
      have hsimp : (A * (9 * (3 + 6 / A)) * (h - 2) ^ 2) / (W A 1 * (h - 2) ^ 3 / (6 * A ^ 4)) ≤
          K / (h - 2) := by
        dsimp [K]
        have hh2_pos : 0 < h - 2 := by linarith
        rw [div_le_div_iff₀ hlow_pos hh2_pos]
        have h1 : A * (9 * (3 + 6 / A)) * (h - 2) ^ 2 * (h - 2) =
            (9 * (3 + 6 / A)) * A * (h - 2) ^ 3 := by ring
        have h2 : 6 * A ^ 5 * (30 + 60 / A) / W A 1 * (W A 1 * (h - 2) ^ 3 / (6 * A ^ 4)) =
            (30 + 60 / A) * A * (h - 2) ^ 3 := by
          field_simp [hA.ne', hW1.ne']
        rw [h1, h2]
        have h3 : 9 * (3 + 6 / A) ≤ 30 + 60 / A := by
          have : 0 < 1 / A := by positivity
          rw [show 6 / A = 6 * (1 / A) by ring, show 60 / A = 60 * (1 / A) by ring]
          linarith
        have h4 : 0 < A * (h - 2) ^ 3 := by positivity
        nlinarith
      exact hstep.trans hsimp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpoly_exp ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with h hh
    unfold R
    exact div_nonneg (mul_nonneg hA.le (W_nonneg h)) (I_area_pos hA (by linarith)).le
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with h hh
    unfold R
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (W_le_poly hA (by linarith)) hA.le)
      (by positivity) (I_area_ge_exp hA hh)

/-- First-order return-energy Melnikov function `ℳ(h) = (1/B - 1/g) * (A * W(A, h)) + (σ - σ₀) * I_area(A, h)`. -/
noncomputable def melnikov (A B g σ σ₀ h : ℝ) : ℝ :=
  (1 / B - 1 / g) * (A * W A h) + (σ - σ₀) * I_area A h

/-- Andronov-Hopf boundary parameter `σ_H = σ₀ - A * (1/B - 1/g)`. -/
noncomputable def σH (A B g σ₀ : ℝ) : ℝ :=
  σ₀ - A * (1 / B - 1 / g)

/-- **Main Theorem (Periodic-Orbit Energy Selection, Uniqueness, and Stability Sign)**:
For `A, B, g > 0` with `B ≠ g`, the first-order return-energy Melnikov function `melnikov A B g σ σ₀`
has a positive zero `h_* > 0` if and only if `σ` lies strictly between `σ₀` and `σ_H`.
When it exists, `h_*` is unique, and:
- for `B > g` (biological regime of Lapuz-Wechselberger Table 2), `ℳ < 0` on `(0, h_*)` and `ℳ > 0` on `(h_*, ∞)`
  (repelling/unstable periodic orbit in the slow direction);
- for `B < g`, `ℳ > 0` on `(0, h_*)` and `ℳ < 0` on `(h_*, ∞)` (attracting/stable periodic orbit). -/
theorem melnikov_unique_root_iff {A B g σ σ₀ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : 0 < g) (hBg : B ≠ g) :
    ((∃ h > 0, melnikov A B g σ σ₀ h = 0) ↔
      min σ₀ (σH A B g σ₀) < σ ∧ σ < max σ₀ (σH A B g σ₀)) ∧
    (min σ₀ (σH A B g σ₀) < σ ∧ σ < max σ₀ (σH A B g σ₀) →
      ∃! hStar : ℝ, 0 < hStar ∧ melnikov A B g σ σ₀ hStar = 0 ∧
        (g < B → (∀ h, 0 < h → h < hStar → melnikov A B g σ σ₀ h < 0) ∧
                 (∀ h, hStar < h → 0 < melnikov A B g σ σ₀ h)) ∧
        (B < g → (∀ h, 0 < h → h < hStar → 0 < melnikov A B g σ σ₀ h) ∧
                 (∀ h, hStar < h → melnikov A B g σ σ₀ h < 0))) := by
  have hdiff_ne : 1 / B - 1 / g ≠ 0 := by
    intro h
    have h1 : 1 / B = 1 / g := sub_eq_zero.mp h
    have h2 : g = B := by field_simp [hB.ne', hg.ne'] at h1; linarith
    exact hBg h2.symm
  have hfactor : ∀ h > 0, melnikov A B g σ σ₀ h =
      I_area A h * ((1 / B - 1 / g) * R A h + (σ - σ₀)) := by
    intro h hh
    unfold melnikov R
    have hI : I_area A h ≠ 0 := (I_area_pos hA hh).ne'
    field_simp [hI]
  have hR_bounds : ∀ h > 0, 0 < R A h ∧ R A h < A := by
    intro h hh
    constructor
    · unfold R
      exact div_pos (mul_pos hA (W_pos hA hh)) (I_area_pos hA hh)
    · have hlt := R_strictAntiOn hA
      -- Since R is strictly decreasing and R(0⁺) = A, for any h > 0 we get R(h) < A
      have h_le : R A h ≤ A := by
        refine ge_of_tendsto (R_tendsto_zero_right hA) ?_
        filter_upwards [Ioo_mem_nhdsGT hh] with x hx
        exact (hlt hx.1 hh hx.2).le
      have hhalf : R A h < R A (h / 2) := hlt (mem_Ioi.mpr (half_pos hh)) (mem_Ioi.mpr hh) (half_lt_self hh)
      have hhalf_le : R A (h / 2) ≤ A := by
        refine ge_of_tendsto (R_tendsto_zero_right hA) ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos hh)] with x hx
        exact (hlt hx.1 (half_pos hh) hx.2).le
      linarith
  have htarget_iff :
      (min σ₀ (σH A B g σ₀) < σ ∧ σ < max σ₀ (σH A B g σ₀)) ↔
        0 < -(σ - σ₀) / (1 / B - 1 / g) ∧ -(σ - σ₀) / (1 / B - 1 / g) < A := by
    unfold σH
    rcases lt_or_gt_of_ne hBg with hlt | hgt
    · have hdpos : 0 < 1 / B - 1 / g := sub_pos.mpr (one_div_lt_one_div_of_lt hB hlt)
      have hmin : min σ₀ (σ₀ - A * (1 / B - 1 / g)) = σ₀ - A * (1 / B - 1 / g) :=
        min_eq_right (by nlinarith)
      have hmax : max σ₀ (σ₀ - A * (1 / B - 1 / g)) = σ₀ :=
        max_eq_left (by nlinarith)
      rw [hmin, hmax, lt_div_iff₀ hdpos, div_lt_iff₀ hdpos]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith
    · have hdneg : 1 / B - 1 / g < 0 := sub_neg.mpr (one_div_lt_one_div_of_lt hg hgt)
      have hmin : min σ₀ (σ₀ - A * (1 / B - 1 / g)) = σ₀ :=
        min_eq_left (by nlinarith)
      have hmax : max σ₀ (σ₀ - A * (1 / B - 1 / g)) = σ₀ - A * (1 / B - 1 / g) :=
        max_eq_right (by nlinarith)
      rw [hmin, hmax, lt_div_iff_of_neg hdneg, div_lt_iff_of_neg hdneg]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  have hexists_unique :
      min σ₀ (σH A B g σ₀) < σ ∧ σ < max σ₀ (σH A B g σ₀) →
      ∃! hStar : ℝ, 0 < hStar ∧ melnikov A B g σ σ₀ hStar = 0 := by
    intro hσ
    let rTarget := -(σ - σ₀) / (1 / B - 1 / g)
    have hrT : 0 < rTarget ∧ rTarget < A := htarget_iff.mp hσ
    -- Pick h₁ > 0 small with R(A, h₁) > rTarget and h₂ > h₁ large with R(A, h₂) < rTarget
    have hev1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), rTarget < R A h :=
      (R_tendsto_zero_right hA).eventually (Ioi_mem_nhds hrT.2)
    have hev2 : ∀ᶠ h in atTop, R A h < rTarget :=
      (R_tendsto_atTop hA).eventually (Iio_mem_nhds hrT.1)
    obtain ⟨h₁, hh₁_pos, hh₁_gt⟩ : ∃ h₁ > 0, rTarget < R A h₁ := by
      have h := (hev1.and self_mem_nhdsWithin).exists
      obtain ⟨x, hx1, hx2⟩ := h
      exact ⟨x, hx2, hx1⟩
    obtain ⟨h₂, hh₂_ge, hh₂_lt⟩ : ∃ h₂ ≥ h₁ + 1, R A h₂ < rTarget := by
      have h := (hev2.and (eventually_ge_atTop (h₁ + 1))).exists
      obtain ⟨x, hx1, hx2⟩ := h
      exact ⟨x, hx2, hx1⟩
    have h12 : h₁ ≤ h₂ := by linarith
    have hcont : ContinuousOn (R A) (Icc h₁ h₂) :=
      (R_continuousOn hA).mono (fun x hx => lt_of_lt_of_le hh₁_pos hx.1)
    obtain ⟨hStar, hhStar_mem, hhStar_eq⟩ :=
      intermediate_value_Icc' h12 hcont ⟨hh₂_lt.le, hh₁_gt.le⟩
    have hhStar_pos : 0 < hStar := lt_of_lt_of_le hh₁_pos hhStar_mem.1
    have hmel0 : melnikov A B g σ σ₀ hStar = 0 := by
      rw [hfactor hStar hhStar_pos, hhStar_eq]
      dsimp [rTarget]
      field_simp [hdiff_ne]
      ring
    refine ⟨hStar, ⟨hhStar_pos, hmel0⟩, ?_⟩
    intro y ⟨hy_pos, hy_mel⟩
    rw [hfactor y hy_pos, mul_eq_zero] at hy_mel
    have hy_lin : (1 / B - 1 / g) * R A y + (σ - σ₀) = 0 :=
      hy_mel.resolve_left (I_area_pos hA hy_pos).ne'
    have hy_R : R A y = rTarget := by
      dsimp [rTarget]
      rw [eq_div_iff hdiff_ne]
      linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (R_strictAntiOn hA hy_pos hhStar_pos hlt).ne' (hy_R.trans hhStar_eq.symm)
    · exact (R_strictAntiOn hA hhStar_pos hy_pos hgt).ne' (hhStar_eq.trans hy_R.symm)
  constructor
  · constructor
    · rintro ⟨h, hh, hmel⟩
      rw [hfactor h hh, mul_eq_zero] at hmel
      have hlin : (1 / B - 1 / g) * R A h + (σ - σ₀) = 0 :=
        hmel.resolve_left (I_area_pos hA hh).ne'
      have hReq : -(σ - σ₀) / (1 / B - 1 / g) = R A h := by
        rw [div_eq_iff hdiff_ne]
        linarith
      rw [htarget_iff, hReq]
      exact hR_bounds h hh
    · intro hσ
      obtain ⟨hStar, ⟨hhStar_pos, hmel0⟩, _⟩ := hexists_unique hσ
      exact ⟨hStar, hhStar_pos, hmel0⟩
  · intro hσ
    obtain ⟨hStar, ⟨hhStar_pos, hmel0⟩, huniq⟩ := hexists_unique hσ
    have hRstar : (1 / B - 1 / g) * R A hStar + (σ - σ₀) = 0 := by
      rw [hfactor hStar hhStar_pos, mul_eq_zero] at hmel0
      exact hmel0.resolve_left (I_area_pos hA hhStar_pos).ne'
    refine ⟨hStar, ⟨hhStar_pos, hmel0, ?_, ?_⟩, fun y hy => huniq y ⟨hy.1, hy.2.1⟩⟩
    · intro hgB
      have hdneg : 1 / B - 1 / g < 0 := sub_neg.mpr (one_div_lt_one_div_of_lt hg hgB)
      constructor
      · intro h hh hlt
        rw [hfactor h hh]
        have hRgt : R A hStar < R A h := R_strictAntiOn hA hh hhStar_pos hlt
        exact mul_neg_of_pos_of_neg (I_area_pos hA hh) (by nlinarith)
      · intro h hgt
        have hh : 0 < h := hhStar_pos.trans hgt
        rw [hfactor h hh]
        have hRlt : R A h < R A hStar := R_strictAntiOn hA hhStar_pos hh hgt
        exact mul_pos (I_area_pos hA hh) (by nlinarith)
    · intro hBg_lt
      have hdpos : 0 < 1 / B - 1 / g := sub_pos.mpr (one_div_lt_one_div_of_lt hB hBg_lt)
      constructor
      · intro h hh hlt
        rw [hfactor h hh]
        have hRgt : R A hStar < R A h := R_strictAntiOn hA hh hhStar_pos hlt
        exact mul_pos (I_area_pos hA hh) (by nlinarith)
      · intro h hgt
        have hh : 0 < h := hhStar_pos.trans hgt
        rw [hfactor h hh]
        have hRlt : R A h < R A hStar := R_strictAntiOn hA hhStar_pos hh hgt
        exact mul_neg_of_pos_of_neg (I_area_pos hA hh) (by nlinarith)

end TumorImmuneSTBT
