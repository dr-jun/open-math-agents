import OMAStatements.S_mo_153004

namespace OMA.P_mo_153004

open MeasureTheory Set
open scoped ENNReal

private lemma deriv_green (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (OMA.S_mo_153004.green x y) (y / (Real.pi * (x ^ 2 + y ^ 2))) 0 := by
  unfold OMA.S_mo_153004.green
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hne : x ^ 2 + y ^ 2 ≠ 0 := ne_of_gt hpos
  have h1 : HasDerivAt (fun t : ℝ => x ^ 2 + (y + t) ^ 2) (2 * y) 0 := by
    have ha : HasDerivAt (fun t : ℝ => y + t) 1 0 := (hasDerivAt_id 0).const_add y
    simpa using (ha.pow 2).const_add (x ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => x ^ 2 + (y - t) ^ 2) (-2 * y) 0 := by
    have ha : HasDerivAt (fun t : ℝ => y - t) (-1) 0 := by
      simpa using (hasDerivAt_id 0).const_sub y
    have := (ha.pow 2).const_add (x ^ 2)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hl1 : HasDerivAt (fun t : ℝ => Real.log (x ^ 2 + (y + t) ^ 2)) (2 * y / (x ^ 2 + y ^ 2)) 0 := by
    simpa using h1.log (by simpa using hne)
  have hl2 : HasDerivAt (fun t : ℝ => Real.log (x ^ 2 + (y - t) ^ 2)) (-2 * y / (x ^ 2 + y ^ 2)) 0 := by
    simpa using h2.log (by simpa using hne)
  have hsub := (hl1.sub hl2).div_const (4 * Real.pi)
  have heq : (2 * y / (x ^ 2 + y ^ 2) - -2 * y / (x ^ 2 + y ^ 2)) / (4 * Real.pi) =
      y / (Real.pi * (x ^ 2 + y ^ 2)) := by
    field_simp [hne, Real.pi_ne_zero]; ring
  rwa [heq] at hsub

private lemma integral_eq_top :
    (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (p.1 / (Real.pi * (p.2 ^ 2 + p.1 ^ 2)))) = ∞ := by
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.1 / (Real.pi * (p.2 ^ 2 + p.1 ^ 2)))) := by fun_prop
  have hrestrict : (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ (univ : Set ℝ)) =
      (volume.restrict (Ioi (0 : ℝ))).prod volume := by
    exact (Measure.prod_restrict (Ioi (0 : ℝ)) (univ : Set ℝ)).symm.trans (by simp [Measure.restrict_univ])
  rw [hrestrict, lintegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (1 / Real.pi) ≤
        ∫⁻ x : ℝ, ENNReal.ofReal (y / (Real.pi * (x ^ 2 + y ^ 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have h1 : ∫⁻ x : ℝ in Icc (-y) y, ENNReal.ofReal (1 / (2 * Real.pi * y)) ≤
        ∫⁻ x : ℝ in Icc (-y) y, ENNReal.ofReal (y / (Real.pi * (x ^ 2 + y ^ 2))) := by
      refine setLIntegral_mono (by fun_prop) fun x hx => ?_
      apply ENNReal.ofReal_le_ofReal
      have hx2 : x ^ 2 ≤ y ^ 2 := by nlinarith [hx.1, hx.2]
      have hy0 : 0 < y := hy
      have hpi : 0 < Real.pi := Real.pi_pos
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : ∫⁻ x : ℝ in Icc (-y) y, ENNReal.ofReal (1 / (2 * Real.pi * y)) =
        ENNReal.ofReal (1 / Real.pi) := by
      have hy0 : 0 < y := hy
      have hpi : 0 < Real.pi := Real.pi_pos
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hy0 : y ≠ 0 := ne_of_gt hy
      field_simp [hy0, Real.pi_ne_zero]; ring
    exact h2 ▸ h1.trans (setLIntegral_le_lintegral _ _)
  have hge : ∫⁻ _y : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (1 / Real.pi) ≤
      ∫⁻ y : ℝ in Ioi (0 : ℝ), ∫⁻ x : ℝ, ENNReal.ofReal (y / (Real.pi * (x ^ 2 + y ^ 2))) :=
    lintegral_mono_ae hinner
  have htop : ∫⁻ _y : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (1 / Real.pi) = ∞ := by
    rw [setLIntegral_const, Real.volume_Ioi]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact top_unique (htop ▸ hge)

end OMA.P_mo_153004

theorem OMA.solution : type_of% @OMA.S_mo_153004.main :=
  ⟨OMA.P_mo_153004.deriv_green, OMA.P_mo_153004.integral_eq_top⟩
