import Mathlib

/-!
# Existence of solutions to a reaction-diffusion problem.

Source: https://mathoverflow.net/questions/132585
Credit: @dr-jun

Local classical existence for the 1D reaction-diffusion Cauchy problem
`u_t - u_xx = f(u)` on `R x (0, T]` with `u(x, 0) = u_0(x)`,
where `u_0 : R -> R` is bounded and continuous and `f : R -> R` is bounded
and continuous but not locally Holder continuous of any degree in `(0, 1]`.
-/

namespace OMA.S_mo_132585

/-- A real function is bounded and continuous on `ℝ`. -/
def IsBoundedContinuous (g : ℝ → ℝ) : Prop :=
  Continuous g ∧ ∃ M : ℝ, ∀ x : ℝ, |g x| ≤ M

/-- A real function is locally `α`-Holder continuous on `ℝ`. -/
def IsLocallyHolder (α : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ y z : ℝ, |y - x| < δ → |z - x| < δ → |f y - f z| ≤ C * |y - z| ^ α

/-- A bounded classical solution to `u_t - u_xx = f(u)` on `ℝ × (0, T]`
with initial datum `u(x, 0) = u₀(x)`. -/
def IsBoundedClassicalSolution (f u₀ : ℝ → ℝ) (T : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  0 < T ∧
  (∃ M : ℝ, ∀ x t : ℝ, 0 ≤ t → t ≤ T → |u (x, t)| ≤ M) ∧
  ContinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) T) ∧
  (∀ x : ℝ, u (x, 0) = u₀ x) ∧
  ∃ ut ux uxx : ℝ × ℝ → ℝ,
    ContinuousOn ut (Set.univ ×ˢ Set.Ioc (0 : ℝ) T) ∧
    ContinuousOn ux (Set.univ ×ˢ Set.Ioc (0 : ℝ) T) ∧
    ContinuousOn uxx (Set.univ ×ˢ Set.Ioc (0 : ℝ) T) ∧
    (∀ x t : ℝ, 0 < t → t ≤ T →
      HasDerivWithinAt (fun s : ℝ => u (x, s)) (ut (x, t)) (Set.Ioc (0 : ℝ) T) t) ∧
    (∀ x t : ℝ, 0 < t → t ≤ T →
      HasDerivAt (fun y : ℝ => u (y, t)) (ux (x, t)) x) ∧
    (∀ x t : ℝ, 0 < t → t ≤ T →
      HasDerivAt (fun y : ℝ => ux (y, t)) (uxx (x, t)) x) ∧
    (∀ x t : ℝ, 0 < t → t ≤ T →
      ut (x, t) - uxx (x, t) = f (u (x, t)))

theorem main :
    ∀ (u₀ f : ℝ → ℝ),
      IsBoundedContinuous u₀ →
      IsBoundedContinuous f →
      (¬ ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ IsLocallyHolder α f) →
      ∃ (T : ℝ) (u : ℝ × ℝ → ℝ), IsBoundedClassicalSolution f u₀ T u := by
  sorry

end OMA.S_mo_132585
