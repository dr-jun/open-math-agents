import Entry

namespace Depletion
open Set

/-- Direct rescaling of the published two reaction equations with original time. -/
theorem rescaled {κ K L V T : ℝ} (hk : 0 < κ)
    {s q : ℝ → ℝ} (pos : ∀ t ∈ Icc 0 T, 0 ≤ s t ∧ 0 ≤ q t)
    (ds : ∀ t ∈ Icc 0 T, HasDerivAt s (-s t/(K+s t)+V*κ*(q t)^2) t)
    (dq : ∀ t ∈ Icc 0 T, HasDerivAt q
      (L*(s t/(K+s t)-V*(q t/(1+q t)+2*κ*(q t)^2))) t) :
    Trajectory (1/κ) K L V T (fun t => κ*s t) (fun t => κ*q t) := by
  refine ⟨fun t ht => ⟨mul_nonneg hk.le (pos t ht).1,mul_nonneg hk.le (pos t ht).2⟩,?_,?_⟩
  · intro t ht
    apply ((ds t ht).const_mul κ).congr_deriv
    simp [hk.ne']; ring
  · intro t ht
    apply ((dq t ht).const_mul κ).congr_deriv
    simp [← mul_assoc,hk.ne']; ring

/-- Initialize the limiting system at the actual scaled entry values. In
the original concentrations the all-time error is bounded by a constant / κ². -/
theorem physical_error {κ K L V T M : ℝ} (hk : 0 < κ) (hK : 0 < K)
    (hL : 0 < L) (hV : 0 < V) (hT : 0 ≤ T) {s q x y : ℝ → ℝ}
    (pos : ∀ t ∈ Icc 0 T, 0 ≤ s t ∧ 0 ≤ q t)
    (ds : ∀ t ∈ Icc 0 T, HasDerivAt s (-s t/(K+s t)+V*κ*(q t)^2) t)
    (dq : ∀ t ∈ Icc 0 T, HasDerivAt q
      (L*(s t/(K+s t)-V*(q t/(1+q t)+2*κ*(q t)^2))) t)
    (hl : Trajectory 0 K L V T x y)
    (hxy : κ*s 0 = x 0 ∧ κ*q 0 = y 0) (hm : κ*(s 0+q 0/L) ≤ M) :
    |s T-x T/κ|+(3/4)*|(q T-y T/κ)/L| ≤
      (((7/4)*(M^2/K^2)+(3/4)*V*(L*M)^2)/min (1/(4*K)) (L*V))/κ^2 := by
  have hc := model_error (by positivity) hK hL hV hT (rescaled hk pos ds dq) hl
    (show κ*s 0+κ*q 0/L ≤ M by simpa only [mul_add,mul_div_assoc] using hm)
  rw [hxy.1,hxy.2,sub_self,sub_self,zero_div,abs_zero,mul_zero,add_zero] at hc
  have hp : 0 < min (1/(4*K)) (L*V) := lt_min (by positivity) (mul_pos hL hV)
  rw [max_eq_right (by positivity)] at hc
  have hu : κ*s T-x T = κ*(s T-x T/κ) := by field_simp
  have hv : (κ*q T-y T)/L = κ*((q T-y T/κ)/L) := by field_simp
  rw [hu,hv,abs_mul,abs_mul,abs_of_pos hk] at hc
  calc
    _ ≤ (((7/4)*(1/κ*M^2/K^2)+(3/4)*V*(1/κ*(L*M)^2))/min (1/(4*K)) (L*V))/κ := by
      apply (le_div_iff₀ hk).mpr
      linarith only [hc]
    _ = _ := by ring

end Depletion
