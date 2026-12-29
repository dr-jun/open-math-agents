import OMAStatements.S_mo_31920

namespace OMA.P_mo_31920

open OMA.S_mo_31920

private lemma deriv_lat (r h t : ℝ) (i : Fin 3) :
    deriv (fun s => latitude r h s i) t = ![-(r * Real.sin t), r * Real.cos t, 0] i := by
  fin_cases i
  · change deriv (fun s => r * Real.cos s) t = -(r * Real.sin t)
    have hd : HasDerivAt (fun s => r * Real.cos s) (r * (-Real.sin t)) t :=
      (Real.hasDerivAt_cos t).const_mul r
    rw [hd.deriv]; ring
  · change deriv (fun s => r * Real.sin s) t = r * Real.cos t
    exact ((Real.hasDerivAt_sin t).const_mul r).deriv
  · change deriv (fun _ => h) t = 0
    exact deriv_const t h

private lemma deriv2_lat (r h t : ℝ) (i : Fin 3) :
    deriv (fun s => deriv (fun u => latitude r h u i) s) t =
      ![-(r * Real.cos t), -(r * Real.sin t), 0] i := by
  have heq : (fun s => deriv (fun u => latitude r h u i) s) =
      fun s => ![-(r * Real.sin s), r * Real.cos s, 0] i := funext fun s => deriv_lat r h s i
  rw [heq]
  fin_cases i
  · change deriv (fun s => -(r * Real.sin s)) t = -(r * Real.cos t)
    exact ((Real.hasDerivAt_sin t).const_mul r).neg.deriv
  · change deriv (fun s => r * Real.cos s) t = -(r * Real.sin t)
    have hd : HasDerivAt (fun s => r * Real.cos s) (r * (-Real.sin t)) t :=
      (Real.hasDerivAt_cos t).const_mul r
    rw [hd.deriv]; ring
  · change deriv (fun _ => (0 : ℝ)) t = 0
    exact deriv_const t 0

private lemma proof : ∀ (r h : ℝ) (hr : 0 < r) (hh : r ^ 2 + h ^ 2 = 1) (t : ℝ),
    sqNorm (latitude r h t) = 1 ∧ latitude r h (t + 2 * Real.pi) = latitude r h t ∧
    sqNorm (fun i => deriv (fun s => latitude r h s i) t) = r ^ 2 ∧
    sqNorm (tangentAcceleration r h t) / r ^ 4 = h ^ 2 / r ^ 2 := by
  intro r h hr hh t
  have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sqNorm, latitude, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hcs, hh]
  · ext i; fin_cases i <;> simp [latitude, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp only [sqNorm, deriv_lat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hcs]
  · have hta0 : tangentAcceleration r h t 0 = r * (r ^ 2 - 1) * Real.cos t := by
      simp [tangentAcceleration, deriv2_lat, latitude]; ring
    have hta1 : tangentAcceleration r h t 1 = r * (r ^ 2 - 1) * Real.sin t := by
      simp [tangentAcceleration, deriv2_lat, latitude]; ring
    have hta2 : tangentAcceleration r h t 2 = r ^ 2 * h := by
      simp [tangentAcceleration, deriv2_lat, latitude]
    have hr2m1 : r ^ 2 - 1 = -h ^ 2 := by linarith [hh]
    have hsq : sqNorm (tangentAcceleration r h t) = r ^ 2 * h ^ 2 := by
      unfold sqNorm
      rw [hta0, hta1, hta2, hr2m1]
      have : (r * (-h ^ 2) * Real.cos t) ^ 2 + (r * (-h ^ 2) * Real.sin t) ^ 2 + (r ^ 2 * h) ^ 2 =
          r ^ 2 * h ^ 4 * (Real.cos t ^ 2 + Real.sin t ^ 2) + r ^ 4 * h ^ 2 := by ring
      rw [this, hcs]
      calc r ^ 2 * h ^ 4 * 1 + r ^ 4 * h ^ 2
          = r ^ 2 * h ^ 2 * (r ^ 2 + h ^ 2) := by ring
        _ = r ^ 2 * h ^ 2 * 1 := by rw [hh]
        _ = r ^ 2 * h ^ 2 := mul_one _
    rw [hsq]
    field_simp [hr.ne']

end OMA.P_mo_31920

theorem OMA.solution : type_of% @OMA.S_mo_31920.main :=
  OMA.P_mo_31920.proof
