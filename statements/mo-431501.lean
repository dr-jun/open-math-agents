import Mathlib

/-!
# The logistic elliptic equation

Source: https://mathoverflow.net/questions/431501
Credit: @dr-jun

The source considers, on a bounded smooth domain `Ω ⊂ ℝ^N`, the Neumann problem

  `-d ΔY = r(x) Y (1 - Y / K(x))` in `Ω`,   `∂Y/∂ν = 0` on `∂Ω`,

with `d > 0` a constant, `r, K ∈ L^∞(Ω)` and constants `r0, k0 > 0` such that `r > r0` and
`K > k0` almost everywhere, and expects: there is a unique strictly positive solution `Y`, and
it is globally asymptotically stable (for the Fisher-KPP evolution equation
`u_t = d Δu + r u (1 - u / K)` with the same boundary condition, of which the problem above is
the steady state).

Readings chosen where the source is silent (each is the standard one):

* Bounded smooth domain: open, connected, bounded, and near every boundary point the set is the
  sublevel set `{ρ < 0}` of a `C^∞` function `ρ` whose derivative does not vanish at that point.
  The dimension is `N ≥ 1`.
* Solution of the elliptic problem: since `r` and `K` are only bounded measurable, classical
  solutions are not available; a solution is a weak solution in `H¹(Ω)`. `H¹(Ω)` is expressed
  directly: `Y` and a weak gradient `G` are square integrable on `Ω`, and `G` is the
  distributional gradient of `Y` (`IsWeakGradient`). The Neumann condition is encoded in the usual
  way by testing against all smooth functions on `ℝ^N`, not only those vanishing near `∂Ω`
  (`IsSteadyState`). No boundedness of the solution is assumed.
* Strictly positive: existence is asserted with a positive essential lower bound (`c ≤ Y` a.e.
  for some `c > 0`), uniqueness among all weak solutions that are positive almost everywhere.
  Equality of solutions is almost everywhere equality on `Ω`.
* Evolution problem: bounded weak (energy) solutions on `[0, ∞)`: `u(t) ∈ L²(Ω)` for every
  `t ≥ 0`, continuous in time with values in `L²(Ω)`, bounded on `Ω × [0, T]` for every `T`,
  `u(t) ∈ H¹(Ω)` for almost every `t` with square integrable gradient on `Ω × (0, T)`, and the
  time-integrated weak form against time-independent smooth test functions
  (`IsEvolutionSolution`). This is the standard class `C([0,T]; L²) ∩ L²(0,T; H¹) ∩ L^∞`.
* Globally asymptotically stable: the phase space is the cone of nonnegative functions of
  `L^∞(Ω)`. (i) Every such initial datum has a solution. (ii) Stability in the sense of Lyapunov,
  in the norm of `L^∞(Ω)`. (iii) Global attractivity: every solution starting from a nonnegative
  initial datum that is not almost everywhere zero converges to `Y` in `L^∞(Ω)` as `t → ∞`
  (the zero datum is excluded because `0` is itself a steady state).
-/

namespace OMA.S_mo_431501

open MeasureTheory Filter Topology Set
open scoped ContDiff

/-- The space `ℝ^N`. -/
abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- A bounded smooth domain of `ℝ^N`: open, connected (in particular nonempty), bounded, and near
every boundary point `x` it coincides with the sublevel set `{ρ < 0}` of a `C^∞` function `ρ`
whose derivative at `x` is not zero. -/
def IsBoundedSmoothDomain {N : ℕ} (Ω : Set (E N)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
  ∀ x ∈ frontier Ω, ∃ (U : Set (E N)) (ρ : E N → ℝ),
    U ∈ 𝓝 x ∧ ContDiff ℝ ∞ ρ ∧ fderiv ℝ ρ x ≠ 0 ∧ Ω ∩ U = {y | ρ y < 0} ∩ U

/-- `G` is the weak (distributional) gradient of `Y` on `Ω`: for every smooth test function `φ`
with compact support inside `Ω` and every direction `v`,
`∫_Ω Y ∂_v φ = - ∫_Ω ⟪G, v⟫ φ`. -/
def IsWeakGradient {N : ℕ} (Ω : Set (E N)) (Y : E N → ℝ) (G : E N → E N) : Prop :=
  ∀ φ : E N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E N, ∫ x in Ω, Y x * fderiv ℝ φ x v = -∫ x in Ω, inner ℝ (G x) v * φ x

/-- `Y ∈ H¹(Ω)` with weak gradient `G`: both are square integrable on `Ω` and `G` is the weak
gradient of `Y`. -/
def IsH1 {N : ℕ} (Ω : Set (E N)) (Y : E N → ℝ) (G : E N → E N) : Prop :=
  MemLp Y 2 (volume.restrict Ω) ∧ MemLp G 2 (volume.restrict Ω) ∧ IsWeakGradient Ω Y G

/-- `Y` is a weak solution in `H¹(Ω)` of `-d ΔY = r Y (1 - Y / K)` in `Ω` with `∂Y/∂ν = 0` on
`∂Ω`: for every smooth `ψ` on `ℝ^N`,
`d ∫_Ω ∇Y · ∇ψ = ∫_Ω r Y (1 - Y / K) ψ`. -/
def IsSteadyState {N : ℕ} (Ω : Set (E N)) (d : ℝ) (r K Y : E N → ℝ) : Prop :=
  ∃ G : E N → E N, IsH1 Ω Y G ∧
    ∀ ψ : E N → ℝ, ContDiff ℝ ∞ ψ →
      d * ∫ x in Ω, fderiv ℝ ψ x (G x) = ∫ x in Ω, r x * Y x * (1 - Y x / K x) * ψ x

/-- `u` is a global bounded weak solution of `u_t = d Δu + r u (1 - u / K)` in `Ω × (0, ∞)` with
`∂u/∂ν = 0` on `∂Ω` and initial datum `u₀`. Here `u t` is the state at time `t ≥ 0`, and `G t` is
its spatial weak gradient (for almost every `t`). -/
def IsEvolutionSolution {N : ℕ} (Ω : Set (E N)) (d : ℝ) (r K u₀ : E N → ℝ)
    (u : ℝ → E N → ℝ) : Prop :=
  ∃ G : ℝ → E N → E N,
    -- initial datum
    u 0 =ᵐ[volume.restrict Ω] u₀ ∧
    -- `u(t) ∈ L²(Ω)` for every `t ≥ 0`
    (∀ t : ℝ, 0 ≤ t → MemLp (u t) 2 (volume.restrict Ω)) ∧
    -- bounded on `Ω × [0, T]` for every `T`
    (∀ T : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume.restrict Ω), |u t x| ≤ M) ∧
    -- continuous on `[0, ∞)` with values in `L²(Ω)`
    (∀ t₀ : ℝ, 0 ≤ t₀ →
      Tendsto (fun t : ℝ => ∫ x in Ω, (u t x - u t₀ x) ^ 2) (𝓝[Ici 0] t₀) (𝓝 0)) ∧
    -- `u(t) ∈ H¹(Ω)` with weak gradient `G(t)` for almost every `t > 0`
    (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), IsH1 Ω (u t) (G t)) ∧
    -- `∇u ∈ L²(Ω × (0, T))` for every `T`
    (∀ T : ℝ, IntegrableOn (fun t : ℝ => ∫ x in Ω, ‖G t x‖ ^ 2) (Icc 0 T)) ∧
    -- the equation, tested against a smooth function of `x` and integrated over `[s, t]`
    (∀ ψ : E N → ℝ, ContDiff ℝ ∞ ψ → ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      IntervalIntegrable
        (fun τ : ℝ => -(d * ∫ x in Ω, fderiv ℝ ψ x (G τ x))
          + ∫ x in Ω, r x * u τ x * (1 - u τ x / K x) * ψ x) volume s t ∧
      (∫ x in Ω, u t x * ψ x) - (∫ x in Ω, u s x * ψ x) =
        ∫ τ in s..t, (-(d * ∫ x in Ω, fderiv ℝ ψ x (G τ x))
          + ∫ x in Ω, r x * u τ x * (1 - u τ x / K x) * ψ x))

/-- On a bounded smooth domain `Ω ⊂ ℝ^N`, with `d > 0` and `r, K ∈ L^∞(Ω)` bounded below almost
everywhere by positive constants, the logistic Neumann problem
`-d ΔY = r Y (1 - Y / K)`, `∂Y/∂ν = 0` has a unique strictly positive solution `Y`, and `Y` is
globally asymptotically stable for `u_t = d Δu + r u (1 - u / K)`, `∂u/∂ν = 0`. -/
theorem main :
    ∀ (N : ℕ) (Ω : Set (E N)) (d k0 r0 : ℝ) (r K : E N → ℝ),
      0 < N → IsBoundedSmoothDomain Ω → 0 < d → 0 < k0 → 0 < r0 →
      MemLp r ⊤ (volume.restrict Ω) → MemLp K ⊤ (volume.restrict Ω) →
      (∀ᵐ x ∂(volume.restrict Ω), r0 < r x) →
      (∀ᵐ x ∂(volume.restrict Ω), k0 < K x) →
      ∃ Y : E N → ℝ,
        -- existence of a strictly positive solution
        IsSteadyState Ω d r K Y ∧
        (∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂(volume.restrict Ω), c ≤ Y x) ∧
        -- uniqueness among positive solutions
        (∀ Z : E N → ℝ, IsSteadyState Ω d r K Z →
          (∀ᵐ x ∂(volume.restrict Ω), 0 < Z x) → Z =ᵐ[volume.restrict Ω] Y) ∧
        -- every bounded nonnegative initial datum has a solution of the evolution problem
        (∀ u₀ : E N → ℝ, MemLp u₀ ⊤ (volume.restrict Ω) →
          (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u₀ x) →
          ∃ u : ℝ → E N → ℝ, IsEvolutionSolution Ω d r K u₀ u) ∧
        -- stability of `Y` in the sense of Lyapunov, in `L^∞(Ω)`
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ u₀ : E N → ℝ, MemLp u₀ ⊤ (volume.restrict Ω) →
            (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u₀ x) →
            (∀ᵐ x ∂(volume.restrict Ω), |u₀ x - Y x| ≤ δ) →
            ∀ u : ℝ → E N → ℝ, IsEvolutionSolution Ω d r K u₀ u →
              ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂(volume.restrict Ω), |u t x - Y x| ≤ ε) ∧
        -- global attractivity of `Y`: convergence in `L^∞(Ω)` from every nonnegative nonzero datum
        (∀ u₀ : E N → ℝ, MemLp u₀ ⊤ (volume.restrict Ω) →
          (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u₀ x) →
          ¬ (u₀ =ᵐ[volume.restrict Ω] 0) →
          ∀ u : ℝ → E N → ℝ, IsEvolutionSolution Ω d r K u₀ u →
            ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
              ∀ᵐ x ∂(volume.restrict Ω), |u t x - Y x| ≤ ε) := by
  sorry

end OMA.S_mo_431501
