import Mathlib

namespace LipolysisPhase
open Set Real

/-- The velocity of scaled DG against the remaining scaled fatty-acid pool. -/
noncomputable def phase (L A B U : ℝ) := -2*L + 4*L*(B+U)/(A+B)

/-- Chain-rule identity from the two scaled kinetic equations. -/
theorem source_phase (L A B U : ℝ) (h : A+B ≠ 0) :
    phase L A B U * (-(A+B)/2) = L*(A-B-2*U) := by
  unfold phase
  field_simp
  ring

/-- Secant formula for the unsaturated phase field, valid also at y=w. -/
theorem secant (d b z y w : ℝ) (hy : z+b*y ≠ 0) (hw : z+b*w ≠ 0) :
    d*(y+y^2)/(z+b*y) - d*(w+w^2)/(z+b*w) =
    (y-w)*(d*(z*(1+y+w)+b*y*w)/((z+b*y)*(z+b*w))) := by
  let u := z+b*y
  let v := z+b*w
  change d*(y+y^2)/u - d*(w+w^2)/v = (y-w)*(d*(z*(1+y+w)+b*y*w)/(u*v))
  have hu : u ≠ 0 := hy
  have hv : v ≠ 0 := hw
  field_simp
  dsimp [u,v]
  ring

theorem secant_lower {d b z y w C : ℝ} (hd : 0 ≤ d) (hz : 0 < z)
    (hy : 0 ≤ y) (hw0 : 0 ≤ w) (hw : 0 < z+b*w) (hc : 0 < z+b*y)
    (hyC : z+b*y ≤ C*z) (hwC : z+b*w ≤ C*z) :
    d*(1+w)/(C^2*z) ≤ d*(z*(1+y+w)+b*y*w)/((z+b*y)*(z+b*w)) := by
  have hCz := lt_of_lt_of_le hc hyC
  have hC : 0 < C := pos_of_mul_pos_left hCz hz.le
  have hn : z*(1+w) ≤ z*(1+y+w)+b*y*w := by nlinarith only [mul_nonneg hy hw.le]
  have hl : d*(1+w)*((z+b*y)*(z+b*w)) ≤ d*(1+w)*((C*z)*(C*z)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hyC hwC hw.le hCz.le) (by positivity)
  have hr := mul_le_mul_of_nonneg_left hn (show 0 ≤ d*(C^2*z) by positivity)
  apply (div_le_div_iff₀ (by positivity) (mul_pos hc hw)).2
  nlinarith only [hl,hr]

/-- A uniform difference estimate between saturated and unsaturated phase velocities. -/
theorem phase_residual {L N N₀ D D₀ z ε m n p h j : ℝ}
    (hL : 0 ≤ L) (hz : 0 < z) (hm : 0 < m) (hn : 0 < n)
    (hε : 0 ≤ ε) (hp : 0 ≤ p) (hh : 0 ≤ h) (hj : 0 ≤ j)
    (hd : m*z ≤ D) (hd₀ : n*z ≤ D₀)
    (hN : |N-N₀| ≤ h*ε*z^2) (hD : |D-D₀| ≤ p*ε*z^2)
    (hN₀ : |N₀| ≤ j*z) :
    |4*L*(N/D-N₀/D₀)| ≤ 4*L*(h/m+j*p/(m*n))*ε*z := by
  have d := lt_of_lt_of_le (mul_pos hm hz) hd
  have d₀ := lt_of_lt_of_le (mul_pos hn hz) hd₀
  have decomp : N/D-N₀/D₀ = (N-N₀)/D+N₀*(D₀-D)/(D*D₀) := by field_simp; ring
  have h1 : |(N-N₀)/D| ≤ (h/m)*ε*z := by
    rw [abs_div,abs_of_pos d]
    apply (div_le_iff₀ d).2
    calc
      _ ≤ h*ε*z^2 := hN
      _ = (h/m)*ε*z*(m*z) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  have h2 : |N₀*(D₀-D)/(D*D₀)| ≤ (j*p/(m*n))*ε*z := by
    rw [abs_div,abs_mul,abs_sub_comm D₀ D,abs_of_pos (mul_pos d d₀)]
    apply (div_le_iff₀ (mul_pos d d₀)).2
    calc
      _ ≤ (j*z)*(p*ε*z^2) := mul_le_mul hN₀ hD (abs_nonneg _) (by positivity)
      _ = (j*p/(m*n))*ε*z*((m*z)*(n*z)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hd hd₀ (by positivity) d.le) (by positivity)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*L by positivity),decomp]
  have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
  calc
    _ ≤ 4*L*((h/m)*ε*z+(j*p/(m*n))*ε*z) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

end LipolysisPhase
