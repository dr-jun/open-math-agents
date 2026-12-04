import OMAStatements.S_mo_368021

open Set Filter OMA.S_mo_368021
open scoped Topology Asymptotics

private theorem slopeOn {U : Set ℝ} (hU : IsOpen U) {f F A : ℝ → ℝ}
    (heq : ∀ t ∈ U, f t = F t) (hF : ∀ t ∈ U, HasDerivAt F (A t) t) :
    ∀ t ∈ U, HasDerivAt f (A t) t := by
  intro t ht
  apply (hF t ht).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds ht] with z hz using heq z hz

private theorem fifth_sign {b k g x y : ℝ} (hk : 0 < k)
    (hg : 0 < g) (hx : 0 < x) (hy : 0 < y) (hd : x < g)
    (hz : k * (-b*x*y*y) - (k+g)*(k*(x-g)*y) = 0) :
    let a := k*(x-g)*y
    let X1 := -b*x*y
    let X2 := -b*(X1*y)
    let X3 := -b*(X2*y + x*a)
    k*(X3*y+3*X1*a) - (k+g)*(k*(X2*y+(x-g)*a)) < 0 := by
  dsimp only
  have hY : b*y = (k+g)*(g-x)/x := by
    apply (eq_div_iff hx.ne').2
    have hprod : (k*y)*((b*y)*x-(k+g)*(g-x)) = 0 := by linarith only [show
      (k*y)*((b*y)*x-(k+g)*(g-x)) = -(k*(-b*x*y*y)-(k+g)*(k*(x-g)*y)) by ring, hz]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_pos hk hy).ne')
  have hbval : b = ((k+g)*(g-x)/x)/y := (eq_div_iff hy.ne').mpr hY
  have hs : 3*k*x^2 < g*(k+g)^2 := by
    have h1 : 0 < 3*k*((g-x)*(g+x)) := by positivity
    nlinarith [mul_nonneg hg.le (sq_nonneg (k-g)), mul_pos (mul_pos hk hg) hg]
  calc
    _ = k*y*(x-g)^2*(k+g)*(3*k*x^2-g*(k+g)^2)/x^2 := by
      rw [hbval]; field_simp; ring
    _ < 0 := by
      apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hx)
      have hsq : 0 < (x-g)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hd.ne)
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hs)

theorem OMA.solution : type_of% @OMA.S_mo_368021.main := by
  intro U hU hconn b k g M hb hk hg S E I R flow h0 hs0 he0 hi0 hr0
  let X := fun t => b*S t
  let Y := I
  let Z := fun t => k*E t-g*I t
  let H := k+g
  let X1 := fun t => -b*X t*Y t
  let A := fun t => k*(X t-g)*Y t-H*Z t
  let J := fun t => k*(X1 t*Y t+(X t-g)*Z t)-H*A t
  let X2 := fun t => -b*(X1 t*Y t+X t*Z t)
  let Q := fun t => k*(X2 t*Y t+2*X1 t*Z t+(X t-g)*A t)-H*J t
  let X3 := fun t => -b*(X2 t*Y t+2*X1 t*Z t+X t*A t)
  let P := fun t => k*(X3 t*Y t+3*X2 t*Z t+3*X1 t*A t+(X t-g)*J t)-H*Q t
  have hX (t) (ht : t ∈ U) : HasDerivAt X (X1 t) t := by
    apply ((flow t ht).1.const_mul b).congr_deriv
    dsimp [X1,X,Y]; ring
  have hY (t) (ht : t ∈ U) : HasDerivAt Y (Z t) t := (flow t ht).2.2.1
  have hZ (t) (ht : t ∈ U) : HasDerivAt Z (A t) t := by
    apply (((flow t ht).2.1.const_mul k).sub ((hY t ht).const_mul g)).congr_deriv
    dsimp [A,H,X,Y,Z]; ring
  have hX1 (t) (ht : t ∈ U) : HasDerivAt X1 (X2 t) t := by
    apply ((((hasDerivAt_const t b).neg).mul (hX t ht)).mul (hY t ht)).congr_deriv
    simp only [X2, Pi.mul_apply, Pi.neg_apply]; ring
  have hA (t) (ht : t ∈ U) : HasDerivAt A (J t) t := by
    apply ((((hasDerivAt_const t k).mul ((hX t ht).sub (hasDerivAt_const t g))).mul (hY t ht)).sub ((hasDerivAt_const t H).mul (hZ t ht))).congr_deriv
    simp only [J, Pi.mul_apply, Pi.sub_apply]; ring
  have hX2 (t) (ht : t ∈ U) : HasDerivAt X2 (X3 t) t := by
    apply (((hasDerivAt_const t b).neg).mul (((hX1 t ht).mul (hY t ht)).add ((hX t ht).mul (hZ t ht)))).congr_deriv
    simp only [X3, Pi.mul_apply, Pi.add_apply, Pi.neg_apply]; ring
  have hJ (t) (ht : t ∈ U) : HasDerivAt J (Q t) t := by
    apply (((hasDerivAt_const t k).mul (((hX1 t ht).mul (hY t ht)).add (((hX t ht).sub (hasDerivAt_const t g)).mul (hZ t ht)))).sub ((hasDerivAt_const t H).mul (hA t ht))).congr_deriv
    simp only [Q, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; ring
  have hQ (t) (ht : t ∈ U) : HasDerivAt Q (P t) t := by
    apply (((hasDerivAt_const t k).mul ((((hX2 t ht).mul (hY t ht)).add (((hasDerivAt_const t (2 : ℝ)).mul (hX1 t ht)).mul (hZ t ht))).add (((hX t ht).sub (hasDerivAt_const t g)).mul (hA t ht)))).sub ((hasDerivAt_const t H).mul (hJ t ht))).congr_deriv
    simp only [P, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; ring
  have d1 := slopeOn hU (fun t ht => (hY t ht).deriv) hZ
  have d2 := slopeOn hU (fun t ht => (d1 t ht).deriv) hA
  have d3 := slopeOn hU (fun t ht => (d2 t ht).deriv) hJ
  have d4 := slopeOn hU (fun t ht => (d3 t ht).deriv) hQ
  have r1 (t) (ht : t ∈ U) := (flow t ht).2.2.2
  have r2 := slopeOn hU (fun t ht => (r1 t ht).deriv)
    (fun t ht => (hY t ht).const_mul g)
  constructor
  · refine ⟨by simpa [hi0] using (r1 0 h0).deriv, ?_⟩
    let mass := fun t => S t + E t + I t + R t
    have hm (t) (ht : t ∈ U) : HasDerivAt mass 0 t := by
      apply (((((flow t ht).1.add (flow t ht).2.1).add (hY t ht)).add (r1 t ht))).congr_deriv
      dsimp [Z]; ring
    let inv := fun t => S t * Real.exp ((b/g)*R t)
    have hv (t) (ht : t ∈ U) : HasDerivAt inv 0 t := by
      apply ((flow t ht).1.mul (((r1 t ht).const_mul (b/g)).exp)).congr_deriv
      field_simp; ring
    intro t ht
    have hmass := hU.is_const_of_deriv_eq_zero hconn (fun t ht => (hm t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hm t ht).deriv) ht h0
    simp [mass,hs0,he0,hi0,hr0] at hmass
    have hinv := hU.is_const_of_deriv_eq_zero hconn (fun t ht => (hv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hv t ht).deriv) ht h0
    simp [inv,hs0,hr0] at hinv
    have hs : S t = (M-1)*Real.exp (-(b/g)*R t) := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      exact (eq_div_iff (Real.exp_ne_zero _)).2 hinv
    refine ⟨hs, ?_, ?_, ?_⟩
    · rw [← hs, (r2 t ht).deriv, (r1 t ht).deriv]
      dsimp [Z]; linear_combination g*k*hmass
    · rw [(r1 t ht).deriv]; field_simp
    · rw [(r2 t ht).deriv, (hY t ht).deriv]
      simp [hg.ne']
  · intro t ht hs hi stationary below
    have hz : Z t = 0 := (hY t ht).deriv.symm.trans stationary
    have ha : A t = curvature b k g (S t) (I t) := by simp [A,hz,curvature,X,Y]
    have hj : J t = cubic b k g (S t) (I t) := by
      simp [J,hz,ha,cubic,X1,X,Y,H]; ring
    refine ⟨(d1 t ht).deriv.trans ha, (d2 t ht).deriv.trans hj, ?_, ?_⟩
    · intro hj0
      have j0 : J t = 0 := (d2 t ht).deriv.symm.trans hj0
      have az : A t = k*(X t-g)*Y t := by simp [A,hz]
      have jz : k*(-b*X t*Y t*Y t) - (k+g)*(k*(X t-g)*Y t) = 0 := by
        simpa [J,hz,az,X1,H] using j0
      rw [(d4 t ht).deriv]
      simpa [P,Q,X3,X2,X1,H,hz,j0,az] using fifth_sign hk hg (mul_pos hb hs) hi below jz
    · -- Taylor expansion on the open solution interval.
      have di : DifferentiableOn ℝ I U := fun z huv => (hY z huv).differentiableAt.differentiableWithinAt
      have dI : DifferentiableOn ℝ (deriv I) U := fun z huv => (d1 z huv).differentiableAt.differentiableWithinAt
      have ddI : ContinuousOn (deriv (deriv I)) U := fun z huv => (d2 z huv).continuousAt.continuousWithinAt
      have c2 : ContDiffOn ℝ 2 I U := by
        change ContDiffOn ℝ (1+1) I U
        rw [contDiffOn_succ_iff_deriv_of_isOpen hU]
        refine ⟨di, by simp, ?_⟩
        change ContDiffOn ℝ (0+1) (deriv I) U
        rw [contDiffOn_succ_iff_deriv_of_isOpen hU]
        exact ⟨dI, by simp, contDiffOn_zero.mpr ddI⟩
      have tay := taylor_isLittleO (n := 2) hconn.convex ht c2
      rw [hU.nhdsWithin_eq ht] at tay
      have heval (z : ℝ) : taylorWithinEval I 2 U t z =
          I t + curvature b k g (S t) (I t) / 2 * (z-t)^2 := by
        rw [taylorWithinEval_succ I 1 U t z, taylorWithinEval_succ I 0 U t z]
        have hcur : deriv (deriv I) t = curvature b k g (S t) (I t) := (d1 t ht).deriv.trans ha
        simp [iteratedDerivWithin_of_isOpen_eq_iterate hU ht, stationary, hcur,
          Nat.factorial, smul_eq_mul, Function.iterate_succ_apply']
        <;> ring
      simpa only [heval] using tay
