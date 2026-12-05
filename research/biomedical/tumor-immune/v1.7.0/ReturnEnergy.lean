import Mathlib

open MeasureTheory

namespace TumourReturn

/-- Here u = 1 / γ₂, v = 1 / β₂, c = κ β₂ γ₂ / (β₂ + γ₂). -/
noncomputable def ell (A u c k : ℝ) := A * u + c - k * (1 + 1 / A)

def firstX (x z A u v c k : ℝ) :=
  x * (u * (z - A)^2 + v * x * (z - A) - c * (z - A) - k * x)

def firstZ (x z A u v c k σ : ℝ) :=
  (1 + A) * v * x * (z - A) - firstX x z A u v c k - A * σ

noncomputable def drift (x z A u v c k σ : ℝ) :=
  (1 - 1 / x) * firstX x z A u v c k + (1 - A / z) * firstZ x z A u v c k σ

noncomputable def moments (z A u v c k σ : ℝ) :=
  (v - u) * (z - A)^2 + (σ + ell A u c k) * ((z - A)^2 / z)

noncomputable def primitive (x z A u v c k σ : ℝ) :=
  v / 2 * (x + z)^2 - (ell A u c k + A*u + (A+1)*v)*x -
    (ell A u c k + A*v)*z + (A*(A*v+k)*x - A^2*ell A u c k) / z +
    (ell A u c k + A*u - A*v + σ - k*(1+1/A))*Real.log x

theorem primitive_rate {x z : ℝ → ℝ} {t A u v c k σ : ℝ}
    (hA : A ≠ 0) (hx : x t ≠ 0) (hz : z t ≠ 0)
    (dx : HasDerivAt x (-x t * (z t - A)) t)
    (dz : HasDerivAt z (z t * (x t - 1)) t) :
    HasDerivAt (fun s => primitive (x s) (z s) A u v c k σ)
      (drift (x t) (z t) A u v c k σ - moments (z t) A u v c k σ) t := by
  let L := ell A u c k
  have d₁ := (((dx.add dz).pow 2).const_mul (v / 2)).sub
    (dx.const_mul (L + A*u + (A+1)*v))
  have d₂ := ((dx.const_mul (A*(A*v+k))).sub_const (A^2*L)).div dz hz
  have d₃ := (dx.log hx).const_mul (L + A*u - A*v + σ - k*(1+1/A))
  have d := (((d₁.sub (dz.const_mul (L + A*v))).add d₂).add d₃)
  apply d.congr_deriv
  dsimp [drift, firstX, firstZ, moments, ell, L]
  field_simp [hA, hx, hz]
  ring

/-- The exact integral identity on every positive closed trajectory of the leading flow. -/
theorem cycle_integral {x z : ℝ → ℝ} {T A u v c k σ : ℝ}
    (hA : 0 < A) (hx : ∀ t, 0 < x t) (hz : ∀ t, 0 < z t)
    (dx : ∀ t, HasDerivAt x (-x t * (z t - A)) t)
    (dz : ∀ t, HasDerivAt z (z t * (x t - 1)) t)
    (xT : x T = x 0) (zT : z T = z 0) :
    (∫ t in (0:ℝ)..T, drift (x t) (z t) A u v c k σ) =
      (v-u) * (∫ t in (0:ℝ)..T, (z t - A)^2) +
      (σ+ell A u c k) * (∫ t in (0:ℝ)..T, (z t - A)^2 / z t) := by
  have X : Continuous x := continuous_iff_continuousAt.mpr (fun t => (dx t).continuousAt)
  have Z : Continuous z := continuous_iff_continuousAt.mpr (fun t => (dz t).continuousAt)
  have hn : ∀ t, z t ≠ 0 := fun t => (hz t).ne'
  have hm : ∀ t, x t ≠ 0 := fun t => (hx t).ne'
  have CJ : Continuous (fun t => (z t - A)^2) := (Z.sub continuous_const).pow _
  have CI := CJ.div Z hn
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
    (a := (0:ℝ)) (b := T)
    (fun t _ => primitive_rate (σ := σ) (u := u) (v := v) (c := c) (k := k)
      hA.ne' (hm t) (hn t) (dx t) (dz t))
    ((CD.sub CM).intervalIntegrable _ _)
  rw [xT, zT, sub_self, intervalIntegral.integral_sub
    (CD.intervalIntegrable _ _) (CM.intervalIntegrable _ _), sub_eq_zero] at e
  rw [e]
  unfold moments
  have iJ : IntervalIntegrable (fun t => (v-u)*(z t - A)^2) volume 0 T :=
    (continuous_const.mul CJ).intervalIntegrable _ _
  have iI : IntervalIntegrable (fun t => (σ+ell A u c k)*((z t - A)^2 / z t)) volume 0 T :=
    (continuous_const.mul CI).intervalIntegrable _ _
  rw [intervalIntegral.integral_add iJ iI, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

end TumourReturn
