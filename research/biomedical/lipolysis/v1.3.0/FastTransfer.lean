import Mathlib

namespace FastTransfer
open Real Set

/-- First two corrections to the scaled graph Q=A+εB+ε²C. -/
noncomputable def first (L V mp : ℝ) := mp/(16*L*V)-1/4
noncomputable def second (L V m mp mpp A : ℝ) :=
  (A^2-first L V mp-2*(first L V mp)^2)/(4*A) -
    mp*first L V mp/(8*L*V*A)+m*mpp/(128*L^2*V^2*A)

/-- Cancellation of both coefficients of the graph-invariance residual. -/
theorem coefficients {L V m mp mpp A B C : ℝ} (hL : 0 < L) (hV : 0 < V)
    (hA : 0 < A) (Aeq : 2*V*A^2=m) :
    ((mp/(4*V*A))*(-m/2)+L*V*(A+4*A*B)=0 ∧
       mpp/(16*L*V)*(-m/2)+(mp/(4*V*A))*(2*V*A*B)+
       L*V*(B-A^2+2*B^2+4*A*C)=0) ↔
      B=first L V mp ∧ C=second L V m mp mpp A := by
  subst m
  let B₀ := first L V mp
  let C₀ := second L V (2*V*A^2) mp mpp A
  have e₁ : mp/(4*V*A)*(-(2*V*A^2)/2)+L*V*(A+4*A*B₀)=0 := by
    dsimp [B₀,first]; field_simp; ring
  have e₂ : mpp/(16*L*V)*(-(2*V*A^2)/2)+mp/(4*V*A)*(2*V*A*B₀)+
      L*V*(B₀-A^2+2*B₀^2+4*A*C₀)=0 := by
    dsimp [C₀,B₀,second,first]; field_simp; ring
  constructor
  · rintro ⟨h₁,h₂⟩
    have mulB : (4*L*V*A)*(B-B₀)=0 := by linear_combination h₁-e₁
    have Bval : B=B₀ := sub_eq_zero.mp ((mul_eq_zero.mp mulB).resolve_left (by positivity))
    subst B
    have mulC : (4*L*V*A)*(C-C₀)=0 := by linear_combination h₂-e₂
    exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp mulC).resolve_left (by positivity))⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨e₁,e₂⟩

/-- Factorization for the actual rational loss and for the derivative along the true substrate. -/
theorem error_equation {ε L V Q H m Hs : ℝ} (hQ : 1+ε*Q ≠ 0) (hH : 1+ε*H ≠ 0) :
    L*(m-V*(ε*Q/(1+ε*Q)+2*Q^2)) - ε*Hs*(-m+V*Q^2) =
      -(L*V*(2*(Q+H)+ε/((1+ε*Q)*(1+ε*H)))+ε*V*Hs*(Q+H))*(Q-H)
      - (ε*Hs*(-m+V*H^2)-L*(m-V*(ε*H/(1+ε*H)+2*H^2))) := by
  field_simp [hQ,hH]; ring

/-- Squared tracking error with coefficient bounded below and a uniformly bounded residual. -/
theorem track_error {ε rate D s t : ℝ} (he : 0 < ε) (hl : 0 < rate) (hst : s ≤ t)
    {e k r : ℝ → ℝ} (de : ∀ x ∈ Icc s t, HasDerivAt e ((-k x*e x-r x)/ε) x)
    (lower : ∀ x ∈ Icc s t, rate ≤ k x) (res : ∀ x ∈ Icc s t, (r x)^2 ≤ D^2) :
    (e t)^2 ≤ exp ((rate/ε)*(s-t))*(e s)^2 +
      (1-exp ((rate/ε)*(s-t)))*(D/rate)^2 := by
  let F := fun x => exp ((rate/ε)*(x-t))*((e x)^2-(D/rate)^2)
  have dF x (hx : x ∈ Icc s t) : HasDerivAt F
      (exp ((rate/ε)*(x-t))/ε * (rate*((e x)^2-(D/rate)^2)+2*(e x)*(-k x*e x-r x))) x := by
    apply (((((hasDerivAt_id' x).sub_const t).const_mul (rate/ε)).exp).mul
      (((de x hx).pow 2).sub_const ((D/rate)^2))).congr_deriv
    dsimp; ring
  have dec : AntitoneOn F (Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (dF x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (dF x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(dF x hx').deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      have bound := mul_nonneg (sub_nonneg.mpr (lower x hx')) (sq_nonneg (e x))
      field_simp [hl.ne']
      nlinarith only [mul_nonneg hl.le bound, sq_nonneg (rate*e x+r x),res x hx']
  have mono := dec (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  dsimp [F] at mono
  rw [sub_self,mul_zero,Real.exp_zero,one_mul] at mono
  linarith only [mono]

end FastTransfer
