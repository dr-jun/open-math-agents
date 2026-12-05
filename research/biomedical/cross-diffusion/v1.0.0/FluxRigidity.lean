import Mathlib

open MeasureTheory Filter Set
open scoped Topology

namespace CrossDiffusion

/-- Coefficient removed from the cross flux for positive densities. -/
noncomputable def loss (z : ℝ) : ℝ := 1 - min 1 z / z

theorem loss_eq_zero {z : ℝ} (hz : 0 < z) (hc : z ≤ 1) : loss z = 0 := by
  simp [loss, min_eq_right hc, ne_of_gt hz]

theorem loss_pos {z : ℝ} (hz : 1 < z) : 0 < loss z := by
  rw [loss, min_eq_left hz.le, sub_pos, div_lt_one (by linarith : 0 < z)]
  exact hz

theorem loss_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ loss z := by
  by_cases hc : z ≤ 1
  · exact (loss_eq_zero hz hc).ge
  · exact (loss_pos (lt_of_not_ge hc)).le

/-- Here r and m are square roots of densities; dr and dm are one component
of their gradients. The right-hand sides give the flux differences in the
original density variables, using ∂ρ = 2 r dr and ∂μ = 2 m dm. -/
theorem flux_subtraction {r m dr dm : ℝ} (hr : 0 < r) (hm : 0 < m) :
    (2*r*dr + r^2*(2*m*dm)) -
        2*r*((1-min 1 (r*m))*dr + min 1 (r*m)*(dr+dm))
      = r^2*loss (r*m)*(2*m*dm) ∧
    (2*m*dm + m^2*(2*r*dr)) -
        2*m*((1-min 1 (r*m))*dm + min 1 (r*m)*(dr+dm))
      = m^2*loss (r*m)*(2*r*dr) := by
  constructor <;> unfold loss <;> field_simp <;> ring

/-- Cross-testing the two flux defects gives the two integral identities
assumed here. On the active region they force both gradient norms to vanish. -/
theorem gradients_vanish {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {z ρ μ gr gm : X → ℝ}
    (hz : ∀ x, 0 < z x) (hr : ∀ x, 0 < ρ x) (hm : ∀ x, 0 < μ x)
    (hi₁ : Integrable (fun x => ρ x * loss (z x) * (gm x)^2) ν)
    (hi₂ : Integrable (fun x => μ x * loss (z x) * (gr x)^2) ν)
    (h₁ : ∫ x, ρ x * loss (z x) * (gm x)^2 ∂ν = 0)
    (h₂ : ∫ x, μ x * loss (z x) * (gr x)^2 ∂ν = 0) :
    ∀ᵐ x ∂ν, 1 < z x → gr x = 0 ∧ gm x = 0 := by
  have pos₁ : ∀ x, 0 ≤ ρ x * loss (z x) * (gm x)^2 :=
    fun x => mul_nonneg (mul_nonneg (hr x).le (loss_nonneg (hz x))) (sq_nonneg _)
  have pos₂ : ∀ x, 0 ≤ μ x * loss (z x) * (gr x)^2 :=
    fun x => mul_nonneg (mul_nonneg (hm x).le (loss_nonneg (hz x))) (sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg pos₁ hi₁).1 h₁,
    (integral_eq_zero_iff_of_nonneg pos₂ hi₂).1 h₂] with x eq₁ eq₂
  intro high
  have hgm : (gm x)^2 = 0 := (mul_eq_zero.mp eq₁).resolve_left
    (mul_pos (hr x) (loss_pos high)).ne'
  have hgr : (gr x)^2 = 0 := (mul_eq_zero.mp eq₂).resolve_left
    (mul_pos (hm x) (loss_pos high)).ne'
  exact ⟨by simpa using hgr, by simpa using hgm⟩

/-- In a connected space, a continuous product locally constant wherever it
exceeds one cannot take both a supercritical and a subcritical value. -/
theorem constant_if_high {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {p : X → ℝ} (hp : Continuous p)
    (hl : ∀ x, 1 < p x → ∀ᶠ y in 𝓝 x, p y = p x)
    {x₀ : X} (h₀ : 1 < p x₀) : ∀ x, p x = p x₀ := by
  let S := p ⁻¹' ({p x₀} : Set ℝ)
  have hclosed : IsClosed S := isClosed_singleton.preimage hp
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hx' : p x = p x₀ := hx
    filter_upwards [hl x (hx' ▸ h₀)] with y hy
    exact hy.trans hx'
  have huniv := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ ⟨x₀, rfl⟩
  intro x
  change x ∈ S
  rw [huniv]
  trivial

end CrossDiffusion
