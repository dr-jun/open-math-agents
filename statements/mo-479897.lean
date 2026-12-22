import Mathlib

/-!
# Boundary length of collapsing Riemannian 2-cylinders

Source: https://mathoverflow.net/questions/479897 (CC BY-SA 4.0)

Let `{C_i}` be a sequence of compact 2-dimensional cylinders with smooth Riemannian metrics having
Gauss curvature at least `-1` and geodesically convex boundary. If `{C_i}` converges in the
Gromov–Hausdorff metric to a compact segment `[0, L]`, must the length of `∂C_i` tend to `0`?

We represent each smooth metric on the cylinder `(ℝ / 2πℤ) × [0, 1]` by a smooth `2π`-periodic
symmetric positive-definite `2 × 2` matrix field `g` on `ℝ × ℝ` (restricted to `ℝ × [0, 1]`),
together with its induced intrinsic Riemannian distance on the quotient cylinder. The Gauss
curvature uses the standard `(1,3)` Riemann tensor formula `K = R_{0101} / det g`, and geodesic
convexity of the two boundary circles `t = 0` and `t = 1` reads `Γ¹₀₀(θ, 0) ≤ 0` and
`Γ¹₀₀(θ, 1) ≥ 0`. `main` states the affirmative answer suggested on the source page.
-/

namespace OMA.S_mo_479897

open Filter
open scoped ContDiff Topology

abbrev Cyl := AddCircle (2 * Real.pi) × Set.Icc (0 : ℝ) 1

noncomputable def proj (p : ℝ × ℝ) : AddCircle (2 * Real.pi) × ℝ := (p.1, p.2)

/-- Determinant of a `2 × 2` matrix. -/
def det2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- Inverse of an invertible `2 × 2` matrix. -/
noncomputable def inv2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := det2 M
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => M 1 1 / d
    | 0, 1 => -M 0 1 / d
    | 1, 0 => -M 1 0 / d
    | 1, 1 => M 0 0 / d

/-- Coordinate partial derivative on `ℝ × ℝ`. -/
noncomputable def pderiv (i : Fin 2) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ f z (if i = 0 then (1, 0) else (0, 1))

/-- Smooth `2π`-periodic symmetric positive-definite metric tensor on `ℝ × [0, 1]`. -/
def IsCylinderMetric (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ i j : Fin 2, ContDiff ℝ ∞ (fun z : ℝ × ℝ => g z i j)) ∧
  (∀ θ t : ℝ, g (θ + 2 * Real.pi, t) = g (θ, t)) ∧
  (∀ θ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, (g (θ, t)).IsSymm ∧ (g (θ, t)).PosDef)

/-- Christoffel symbols of the Levi-Civita connection of `g`. -/
noncomputable def christoffel (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (z : ℝ × ℝ) (k i j : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin 2, inv2 (g z) k m *
    (pderiv i (fun w => g w j m) z + pderiv j (fun w => g w i m) z -
      pderiv m (fun w => g w i j) z)

/-- Riemann curvature tensor component `R^l_{ijk}`. -/
noncomputable def riemann13 (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (z : ℝ × ℝ) (l i j k : Fin 2) : ℝ :=
  pderiv j (fun w => christoffel g w l i k) z -
    pderiv k (fun w => christoffel g w l i j) z +
    ∑ m : Fin 2,
      (christoffel g z l j m * christoffel g z m i k -
        christoffel g z l k m * christoffel g z m i j)

/-- Gauss curvature `K = R_{0101} / det g`. -/
noncomputable def gaussCurvature (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ × ℝ) : ℝ :=
  (g z 0 0 * riemann13 g z 0 1 0 1 + g z 0 1 * riemann13 g z 1 1 0 1) / det2 (g z)

/-- Length of a `C¹` curve in `ℝ × [0, 1]` under the metric `g`. -/
noncomputable def curveLength (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ → ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    let v := deriv γ s
    Real.sqrt (g (γ s) 0 0 * v.1 ^ 2 + 2 * g (γ s) 0 1 * v.1 * v.2 + g (γ s) 1 1 * v.2 ^ 2)

/-- Intrinsic Riemannian distance induced by `g` on the cylinder `(ℝ / 2πℤ) × [0, 1]`. -/
noncomputable def riemannianDist (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p q : Cyl) : ℝ :=
  sInf {len : ℝ | ∃ γ : ℝ → ℝ × ℝ, ContDiff ℝ 1 γ ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).2 ∈ Set.Icc (0 : ℝ) 1) ∧
    proj (γ 0) = (p.1, p.2.1) ∧ proj (γ 1) = (q.1, q.2.1) ∧
    len = curveLength g γ}

/-- Total length of the two boundary circles `t = 0` and `t = 1`. -/
noncomputable def boundaryLength (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (g (θ, 0) 0 0)) +
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (g (θ, 1) 0 0))

/-- Compact 2-cylinders with `K ≥ -1` and geodesically convex boundary converging in
Gromov–Hausdorff distance to a segment `[0, L]` have total boundary length tending to `0`. -/
theorem main :
    ∀ (L : ℝ) (hL : 0 < L)
      (g : ℕ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (m : ℕ → MetricSpace Cyl),
      (∀ i : ℕ, IsCylinderMetric (g i)) →
      (∀ i : ℕ, ∀ p q : Cyl, @dist Cyl (m i).toDist p q = riemannianDist (g i) p q) →
      ∀ (hc : ∀ i : ℕ, @CompactSpace Cyl (m i).toUniformSpace.toTopologicalSpace),
      (∀ i : ℕ, ∀ θ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, -1 ≤ gaussCurvature (g i) (θ, t)) →
      (∀ i : ℕ, ∀ θ : ℝ, christoffel (g i) (θ, 0) 1 0 0 ≤ 0 ∧
        0 ≤ christoffel (g i) (θ, 1) 1 0 0) →
      Tendsto (fun i : ℕ =>
        @GromovHausdorff.ghDist Cyl (Set.Icc (0 : ℝ) L)
          (m i) ⟨(0, ⟨0, by norm_num⟩)⟩ (hc i)
          inferInstance ⟨⟨0, le_rfl, hL.le⟩⟩ (isCompact_iff_compactSpace.mp isCompact_Icc))
        atTop (𝓝 0) →
      Tendsto (fun i : ℕ => boundaryLength (g i)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_479897
