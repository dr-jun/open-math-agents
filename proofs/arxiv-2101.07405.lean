import OMAStatements.S_arxiv_2101_07405

open OMA.S_arxiv_2101_07405 Set MeasureTheory Filter
open scoped Topology

namespace OMA.ChemotaxisEnergy

private noncomputable def density (w v a b : ℝ) := (w*a^2+v*b^2)/2
private noncomputable def rate (w v a b atime btime : ℝ) := w*a*atime+v*b*btime

private noncomputable def flux (D m x w v vx a ax b bx : ℝ) :=
  w*a*ax - a*v*b + D*v*b*bx + D/2*vx*b^2 + m/2*(2*x-1)*a^2

private noncomputable def baseD (D w u v vx a ax axx b bx bxx : ℝ) :=
  -vx*w*a*ax + w*ax^2+w*a*axx - ax*v*b-a*vx*b-a*v*bx
  + D*vx*b*bx+D*v*bx^2+D*v*b*bxx + (u*v/2)*b^2+D*vx*b*bx

private theorem productBound {h m x y : ℝ} (hm : 0 ≤ m) (hs : |h| ≤ m/4) :
    |h*x*y| ≤ m/8*(x^2+y^2) := by
  rw [abs_mul, abs_mul]
  have hh := mul_le_mul_of_nonneg_right hs (mul_nonneg (abs_nonneg x) (abs_nonneg y))
  nlinarith [sq_abs x, sq_abs y, mul_nonneg hm (show 0 ≤ (|x|-|y|)^2 from sq_nonneg _),
    show m * |x|^2 = m*x^2 by rw [sq_abs],
    show m * |y|^2 = m*y^2 by rw [sq_abs]]

private theorem pointBound (D s m K x w u v vx a ax axx b bx bxx atime btime : ℝ)
    (hm : 0 < m) (hk : 0 < K) (hx : x ∈ I)
    (hinv : w*u = 1) (hw : m ≤ w) (hv : m ≤ D*v) (hu : m ≤ u*v/2)
    (wK : w ≤ K) (vK : v ≤ K)
    (ha : atime = axx-vx*ax-(u+s*ax)*(vx*b+v*bx))
    (hb : v*btime = D*v*bxx+2*D*vx*bx-v*ax*(1+s*b))
    (hs1 : |s*w*a*v| ≤ m/4) (hs2 : |s*w*a*vx| ≤ m/4) (hs3 : |s*v*ax| ≤ m/4) :
    rate w v a b atime btime + (m/K)*density w v a b ≤
      baseD D w u v vx a ax axx b bx bxx + m/2*(2*a^2+2*(2*x-1)*a*ax) := by
  have bal : baseD D w u v vx a ax axx b bx bxx - rate w v a b atime btime =
      w*ax^2 + D*v*bx^2 + (u*v/2)*b^2 +
      (s*w*a*v)*ax*bx + (s*w*a*vx)*ax*b + (s*v*ax)*b*b := by
    unfold baseD rate
    rw [ha]
    linear_combination -(b * hb) + (a*(vx*b+v*bx))*hinv
  have ecap : (m/K)*density w v a b ≤ m/2*(a^2+b^2) := by
    have hed : density w v a b ≤ K/2*(a^2+b^2) := by
      unfold density
      nlinarith [mul_le_mul_of_nonneg_right wK (sq_nonneg a),mul_le_mul_of_nonneg_right vK (sq_nonneg b)]
    calc
      _ ≤ m/K*(K/2*(a^2+b^2)) := mul_le_mul_of_nonneg_left hed (div_nonneg hm.le hk.le)
      _ = _ := by field_simp
  have cross (c h j : ℝ) (hn : |c| ≤ m/4) : -(m/8*(h^2+j^2)) ≤ c*h*j :=
    (abs_le.mp (productBound hm.le hn)).1
  have dis : m/2*(ax^2+b^2+bx^2) ≤ baseD D w u v vx a ax axx b bx bxx -
      rate w v a b atime btime := by
    rw [bal]
    nlinarith [cross _ ax bx hs1,cross _ ax b hs2,cross _ b b hs3,
      mul_le_mul_of_nonneg_right hw (sq_nonneg ax),mul_le_mul_of_nonneg_right hu (sq_nonneg b),
      mul_le_mul_of_nonneg_right hv (sq_nonneg bx),mul_nonneg hm.le (sq_nonneg ax),
      mul_nonneg hm.le (sq_nonneg bx)]
  have hr : 0 ≤ 1-(2*x-1)^2 := by
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have corr : 0 ≤ m*(a^2+ax^2+2*(2*x-1)*a*ax) := by
    apply mul_nonneg hm.le
    nlinarith [sq_nonneg (a+(2*x-1)*ax),mul_nonneg hr (sq_nonneg ax)]
  linarith [show 0 ≤ m*bx^2 by positivity]

private theorem differentiateAverage (F G : ℝ → ℝ → ℝ)
    (hc : Continuous (Function.uncurry F)) (hd : Continuous (Function.uncurry G))
    (h : ∀ t x, x ∈ I → HasDerivAt (fun t => F t x) (G t x) t) (t : ℝ) :
    HasDerivAt (fun t => ∫ x in (0:ℝ)..1, F t x) (∫ x in (0:ℝ)..1, G t x) t := by
  have hcmp := (isCompact_Icc (a:=t-1) (b:=t+1)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  obtain ⟨C,hC⟩ := hcmp.exists_bound_of_continuousOn hd.continuousOn
  have slice (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g)) (s : ℝ) :
      Continuous (g s) := hg.comp (continuous_const.prodMk continuous_id)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:=Set.Icc (t-1) (t+1)) (bound:=fun _ => C) (Icc_mem_nhds (by linarith) (by linarith))
    (.of_forall fun s => (slice F hc s).aestronglyMeasurable)
    ((slice F hc t).intervalIntegrable ..) ((slice G hd t).aestronglyMeasurable)
    (.of_forall fun x hx s hs => hC (s,x) ⟨hs,by simpa [uIoc_of_le zero_le_one] using Ioc_subset_Icc_self (show x ∈ Ioc (0:ℝ) 1 by simpa using hx)⟩)
    intervalIntegrable_const
    (.of_forall fun x hx s _ => h s x (Ioc_subset_Icc_self (by simpa using hx)))).2

private theorem fluxDerivative {D : ℝ} (p : Profile D) (f z : Perturbation)
    (m t x : ℝ) (hD : D ≠ 0) (hx : x ∈ I) :
    HasDerivAt (fun x => flux D m x (p.W x) (p.V x) (p.Vx x)
      (f.val t x) (f.dx t x) (z.val t x) (z.dx t x))
      (baseD D (p.W x) (p.U x) (p.V x) (p.Vx x) (f.val t x) (f.dx t x)
        (f.dxx t x) (z.val t x) (z.dx t x) (z.dxx t x) +
       m/2*(2*(f.val t x)^2+2*(2*x-1)*(f.val t x)*(f.dx t x))) x := by
  have ha := f.spaceD t x hx
  have hab := f.spaceDD t x hx
  have hb := z.spaceD t x hx
  have hbb := z.spaceDD t x hx
  have hw := p.weightD x hx
  have hv := p.signalD x hx
  have hvx := p.signalDD x hx
  have h1 := ((hw.mul ha).mul hab).sub ((ha.mul hv).mul hb)
  have h2 := ((hv.const_mul D).mul hb).mul hbb
  have h3 := (hvx.const_mul (D/2)).mul (hb.pow 2)
  have h4 := ((((hasDerivAt_id x).const_mul 2).sub_const 1).const_mul (m/2)).mul (ha.pow 2)
  convert! (((h1.add h2).add h3).add h4) using 1
  unfold baseD
  simp only [id_eq, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

private theorem spatial (j : Perturbation) (t : ℝ) :
    Continuous (j.val t) ∧ Continuous (j.dx t) ∧
    Continuous (j.dxx t) ∧ Continuous (j.dt t) := by
  exact ⟨j.c.comp (continuous_const.prodMk continuous_id),j.cx.comp (continuous_const.prodMk continuous_id),
    j.cxx.comp (continuous_const.prodMk continuous_id),j.ct.comp (continuous_const.prodMk continuous_id)⟩

end OMA.ChemotaxisEnergy

open OMA.ChemotaxisEnergy

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_07405.main := by
  intro D T s m K p f z hD hm hK weights boundary eqs small
  let den := fun t x => density (p.W x) (p.V x) (f.val t x) (z.val t x)
  let der := fun t x => rate (p.W x) (p.V x) (f.val t x) (z.val t x) (f.dt t x) (z.dt t x)
  have cw := p.wCont
  have cv := p.vCont
  have cu := p.uCont
  have cVx := p.vxCont
  have cden : Continuous (Function.uncurry den) := by
    change Continuous (fun q : ℝ × ℝ => (p.W q.2 * (Function.uncurry f.val q)^2 +
      p.V q.2 * (Function.uncurry z.val q)^2)/2)
    exact (((cw.comp continuous_snd).mul (f.c.pow 2)).add ((cv.comp continuous_snd).mul (z.c.pow 2))).div_const 2
  have cder : Continuous (Function.uncurry der) := by
    change Continuous (fun q : ℝ × ℝ => p.W q.2 * Function.uncurry f.val q * Function.uncurry f.dt q +
      p.V q.2 * Function.uncurry z.val q * Function.uncurry z.dt q)
    exact (((cw.comp continuous_snd).mul f.c).mul f.ct).add (((cv.comp continuous_snd).mul z.c).mul z.ct)
  have hE (t : ℝ) : HasDerivAt (energy p f z) (∫ x in (0:ℝ)..1, der t x) t := by
    apply differentiateAverage den der cden cder _ t
    intro u x hx
    have h := ((((f.timeD u x hx).pow 2).const_mul (p.W x)).add
      (((z.timeD u x hx).pow 2).const_mul (p.V x))).div_const 2
    convert! h using 1
    unfold der rate
    ring
  have slope (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ x in (0:ℝ)..1, der t x) + m/K * energy p f z t ≤ 0 := by
    let fluxT := fun x => flux D m x (p.W x) (p.V x) (p.Vx x)
      (f.val t x) (f.dx t x) (z.val t x) (z.dx t x)
    let rhs := fun x => baseD D (p.W x) (p.U x) (p.V x) (p.Vx x) (f.val t x) (f.dx t x)
      (f.dxx t x) (z.val t x) (z.dx t x) (z.dxx t x) +
      m/2*(2*(f.val t x)^2+2*(2*x-1)*(f.val t x)*(f.dx t x))
    have rhsCont : Continuous rhs := by
      obtain ⟨c1,c2,c3,_⟩ := spatial f t
      obtain ⟨c4,c5,c6,_⟩ := spatial z t
      unfold rhs baseD
      fun_prop
    have cd : Continuous (den t) := cden.comp (continuous_const.prodMk continuous_id)
    have cr : Continuous (der t) := cder.comp (continuous_const.prodMk continuous_id)
    have h := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) zero_le_one
      ((cr.add (cd.const_mul (m/K))).intervalIntegrable ..) (rhsCont.intervalIntegrable ..)
      (fun x hx => pointBound D s m K x _ _ _ _ _ _ _ _ _ _ _ _ hm hK hx (p.inverse x hx)
        (weights x hx).1 (weights x hx).2.1 (weights x hx).2.2.1 (weights x hx).2.2.2.1
        (weights x hx).2.2.2.2 (eqs t ht x hx).1 (eqs t ht x hx).2
        (small t ht x hx).1 (small t ht x hx).2.1 (small t ht x hx).2.2)
    have hind : (∫ x in (0:ℝ)..1, rhs x) = fluxT 1 - fluxT 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => fluxDerivative p f z m t x hD.ne' (by simpa using hx)) (rhsCont.intervalIntegrable ..)
    obtain ⟨f0,f1,z0,z1⟩ := boundary t ht
    change (∫ x in (0:ℝ)..1, der t x + m/K * den t x) ≤ _ at h
    rw [intervalIntegral.integral_add (cr.intervalIntegrable ..)
      ((cd.const_mul _).intervalIntegrable ..),intervalIntegral.integral_const_mul,hind] at h
    simpa [fluxT,flux,f0,f1,z0,z1,den,density,energy] using h
  let G := fun t => Real.exp ((m/K)*t) * energy p f z t
  have hG (t : ℝ) : HasDerivAt G (Real.exp ((m/K)*t)*
      ((∫ x in (0:ℝ)..1, der t x) + m/K*energy p f z t)) t := by
    convert! ((((hasDerivAt_id t).const_mul (m/K)).exp).mul (hE t)) using 1
    simp only [id_eq]
    ring
  have hAnti : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (fun t _ => (hG t).continuousAt.continuousWithinAt)
      (fun t _ => (hG t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hG t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (slope t (interior_subset ht))
  intro t ht
  have hh := hAnti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp [G] at hh
  have hcancel := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-(m/K)*t)).le
  rwa [← mul_assoc,← Real.exp_add,show -(m/K)*t+(m/K)*t=0 by ring,Real.exp_zero,one_mul] at hcancel
