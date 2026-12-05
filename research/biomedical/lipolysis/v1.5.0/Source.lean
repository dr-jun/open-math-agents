import Mathlib

namespace LipolysisClock
open Real Set

/-- The TG and DG subsystem in Eliaš et al., Eq. (2.2). -/
structure Source (K L V κ T : ℝ) (s q : ℝ → ℝ) : Prop where
  start : s 0 = 1 ∧ q 0 = 0
  pos : ∀ t ∈ Icc 0 T, 0 ≤ s t ∧ 0 ≤ q t
  ds : ∀ t ∈ Icc 0 T, HasDerivAt s (-s t/(K+s t)+V*κ*(q t)^2) t
  dq : ∀ t ∈ Icc 0 T, HasDerivAt q
    (L*(s t/(K+s t)-V*(q t/(1+q t)+2*κ*(q t)^2))) t

noncomputable def pool (L : ℝ) (s q : ℝ → ℝ) (t : ℝ) := s t+q t/(2*L)

/-- Starting with TG only, DG cannot cross the TG nullcline. -/
theorem tg_nullcline {K L V κ T : ℝ} {s q : ℝ → ℝ} (hK : 0 < K) (hL : 0 < L)
    (hV : 0 < V) (hk : 0 < κ) (sol : Source K L V κ T s q) :
    ∀ t ∈ Icc 0 T, V*κ*(q t)^2 ≤ s t/(K+s t) := by
  let f := fun t => V*κ*(q t)^2-s t/(K+s t)
  have df t (ht : t ∈ Icc 0 T) : HasDerivAt f
      ((V*κ)*(2*q t)*(L*(s t/(K+s t)-V*(q t/(1+q t)+2*κ*(q t)^2))) -
       K*(-s t/(K+s t)+V*κ*(q t)^2)/(K+s t)^2) t := by
    have hs := (sol.pos t ht).1
    convert! (((sol.dq t ht).pow 2).const_mul (V*κ)).sub
      ((sol.ds t ht).div ((sol.ds t ht).const_add K) (by positivity)) using 1
    simp only [Nat.reduceSub,pow_one,Nat.cast_ofNat]
    field_simp; ring
  intro t ht
  suffices hb : f t ≤ 0 by exact sub_nonpos.mp hb
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  have start : f 0 ≤ b := by
    simp only [f,sol.start.1,sol.start.2,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,zero_sub]
    linarith [one_div_pos.mpr (show 0 < K+1 by linarith)]
  apply image_le_of_deriv_right_lt_deriv_boundary (fun t h => (df t h).continuousAt.continuousWithinAt)
    (fun t h => (df t ⟨h.1,h.2.le⟩).hasDerivWithinAt) (B := fun _ => b) start (fun _ => hasDerivAt_const _ b) _ ht
  intro r hr eq
  obtain ⟨hs,hq⟩ := sol.pos r ⟨hr.1,hr.2.le⟩
  have hden : 0 < K+s r := by positivity
  have hb1 : 0 < V*κ*(q r)^2 - s r/(K+s r) := by simpa [f] using eq.trans_gt hb
  have hds : 0 < -s r/(K+s r)+V*κ*(q r)^2 := by rw [neg_div]; linarith
  have qterm := div_nonneg hq (by positivity : (0:ℝ) ≤ 1+q r)
  have neg : L*(s r/(K+s r)-V*(q r/(1+q r)+2*κ*(q r)^2)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hL.le
    nlinarith only [hb1,mul_nonneg hV.le qterm,mul_nonneg (mul_pos hV hk).le (sq_nonneg (q r))]
  have a := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ V*κ*(2*q r) by positivity) neg
  have b' := div_pos (mul_pos hK hds) (sq_pos_of_pos hden)
  linarith

theorem pool_deriv {K L V κ T : ℝ} {s q : ℝ → ℝ} (hL : 0 < L)
    (sol : Source K L V κ T s q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (pool L s q) (-(s t/(K+s t)+V*(q t/(1+q t)))/2) t := by
  apply ((sol.ds t ht).add ((sol.dq t ht).div_const (2*L))).congr_deriv
  field_simp; ring

theorem pool_le_one {K L V κ T : ℝ} {s q : ℝ → ℝ} (hK : 0 < K) (hL : 0 < L)
    (hV : 0 < V) (sol : Source K L V κ T s q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    pool L s q t ≤ 1 := by
  have h0 : pool L s q 0 = 1 := by simp [pool,sol.start.1,sol.start.2]
  rw [← h0]
  have mon : AntitoneOn (pool L s q) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun r hr => (pool_deriv hL sol hr).continuousAt.continuousWithinAt)
      (fun r hr => (pool_deriv hL sol (interior_subset hr)).differentiableAt.differentiableWithinAt)
    intro r hr
    rw [(pool_deriv hL sol (interior_subset hr)).deriv]
    obtain ⟨hs,hq⟩ := sol.pos r (interior_subset hr)
    have h : 0 ≤ s r/(K+s r)+V*(q r/(1+q r)) := by positivity
    linarith
  exact mon ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1
end LipolysisClock
