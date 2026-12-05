import ClockRate

namespace LipolysisClock
open Real Set

/-- Passage-time error for Eq. (2.2) with unit TG and zero DG initially.
At a prescribed level η, take T with z T = η. Here z = 1 - f/2 for the
released fatty acid concentration f. -/
theorem passage_time {K L V κ a T : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hk : 0 < κ) (ha : 0 < a)
    (ha1 : a ≤ 1/(2*(K+1))) (ha2 : a ≤ L*V/(1+2*L))
    (hT : 0 ≤ T) (sol : Source K L V κ T s q)
    (hz : ∀ t ∈ Icc 0 T, 0 < pool L s q t) :
    let z := pool L s q T
    |T - (2*(1-z)-2*K*log z)| ≤
      (2*(1/(2*L)+V*(K+1))/(a*sqrt (K*V*κ)))*(1/sqrt z - 1) := by
  let Z := pool L s q
  let v := fun t => -(s t/(K+s t)+V*(q t/(1+q t)))/2
  let D := 1/(2*L)+V*(K+1)
  let r := sqrt (K*V*κ)
  let C := 2*D/(a*r)
  let E := fun t => t+2*(K*log (Z t)+Z t)
  let U := fun t => C / sqrt (Z t)
  let e := fun t => 1+2*(K/Z t+1)*v t
  let u := fun t => -C*v t/(2*Z t*sqrt (Z t))
  have rr : 0 < r := sqrt_pos.mpr (by positivity)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have dE t (ht : t ∈ Icc 0 T) : HasDerivAt E (e t) t := by
    have dz : HasDerivAt Z (v t) t := pool_deriv hL sol ht
    apply ((hasDerivAt_id' t).add ((((dz.log (hz t ht).ne').const_mul K).add dz).const_mul 2)).congr_deriv
    dsimp [e]; ring
  have dU t (ht : t ∈ Icc 0 T) : HasDerivAt U (u t) t := by
    have dz : HasDerivAt Z (v t) t := pool_deriv hL sol ht
    have zpos : 0 < Z t := hz t ht
    have sqp := sqrt_pos.mpr zpos
    convert! (hasDerivAt_const t C).div ((hasDerivAt_sqrt zpos.ne').comp t dz) sqp.ne' using 1
    simp only [zero_mul,zero_sub]
    dsimp [u]
    field_simp
    nlinarith only [congrArg (fun a : ℝ => 2*C*v t*sqrt (Z t)*a) (sq_sqrt zpos.le),
      congrArg (fun a : ℝ => 2*C*v t*a) (sq_sqrt zpos.le)]
  have slope t (ht : t ∈ Icc 0 T) : |e t| ≤ u t := by
    obtain ⟨slow,err⟩ := clock_rates hK hL hV hk ha ha1 ha2 sol ht (hz t ht)
    change a*Z t ≤ -v t at slow
    change |e t| * sqrt (Z t) ≤ D/r at err
    have zpos : 0 < Z t := hz t ht
    have sp := sqrt_pos.mpr zpos
    have L1 := (le_div_iff₀ rr).mp err
    have L2 := mul_le_mul_of_nonneg_right L1 (mul_pos ha zpos).le
    have L3 := mul_le_mul_of_nonneg_left slow hD
    dsimp [u,C]
    rw [show -(2*D/(a*r))*v t/(2*Z t*sqrt (Z t)) = -(D*v t)/(a*r*Z t*sqrt (Z t)) by ring]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [L2,L3]
  have down (sign : ℝ) (signB : |sign| ≤ 1) :
      AntitoneOn (fun t => sign*E t-U t) (Icc 0 T) := by
    have der t (ht : t ∈ Icc 0 T) := ((dE t ht).const_mul sign).sub (dU t ht)
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (der t ht).continuousAt.continuousWithinAt)
      (fun t ht => (der t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t hit
    have ht := interior_subset hit
    rw [(der t ht).deriv]
    have upper : sign*e t ≤ |e t| := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) signB)
    linarith [slope t ht]
  have a1 := down 1 (by norm_num) (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have a2 := down (-1) (by norm_num) (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have at0 : Z 0 = 1 := by simp [Z,pool,sol.start.1,sol.start.2]
  simp only [E,U,at0,log_one,mul_zero,zero_add,sqrt_one,div_one,one_mul,neg_one_mul] at a1 a2
  change |T-(2*(1-Z T)-2*K*log (Z T))| ≤ C*(1/sqrt (Z T)-1)
  rw [show C*(1/sqrt (Z T)-1) = C/sqrt (Z T)-C by ring]
  apply abs_le.mpr
  constructor <;> linarith only [a1,a2]
end LipolysisClock
