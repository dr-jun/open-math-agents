import OMAStatements.S_arxiv_2107_11106

namespace TumourInvasion

open Set Filter Real OMA.S_arxiv_2107_11106
open scoped Topology

private theorem monoOn_segment {l r : ℝ} {f v : ℝ → ℝ}
    (df : ∀ x, HasDerivAt f (v x) x) (sign : ∀ x ∈ Icc l r, 0 ≤ v x) :
    MonotoneOn f (Icc l r) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l r)
    (fun x _ => (df x).continuousAt.continuousWithinAt)
    (fun x _ => (df x).hasDerivWithinAt) (fun x hx => sign x (interior_subset hx))

private noncomputable def den (c w z : ℝ) := (z-c/2)^2 + w^2
private noncomputable def phase (c w z : ℝ) :=
  log (den c w z) / 2 + c/(2*w) * arctan ((z-c/2)/w)

private theorem dphase {c w : ℝ} (hw : 0 < w) (z : ℝ) :
    HasDerivAt (phase c w) (z / den c w z) z := by
  have hq : 0 < den c w z := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hw)
  have hD := ((((hasDerivAt_id' z).sub_const (c/2)).pow 2).add_const (w^2))
  have h := ((hD.log hq.ne').div_const 2).add
    (((((hasDerivAt_id' z).sub_const (c/2)).div_const w).arctan).const_mul (c/(2*w)))
  apply h.congr_deriv
  dsimp [den, id]
  have hp : 0 < w^2 + (z-c/2)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hw) (sq_nonneg _)
  field_simp [hw.ne', den] ; ring

private theorem phase_range {c w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    phase c w c - phase c w 0 < c * π / (2*w) := by
  have hden : den c w c = den c w 0 := by unfold den; ring
  have hsym : (0 - c/2)/w = -((c-c/2)/w) := by ring
  unfold phase
  rw [hden, hsym, arctan_neg]
  have h := mul_lt_mul_of_pos_left (arctan_lt_pi_div_two ((c-c/2)/w))
    (show 0 < c/(2*w) by positivity)
  linarith only [h, show c/(2*w)*(π/2)*2 = c*π/(2*w) by ring]

private theorem phase_monotone {c w : ℝ} (hw : 0 < w) :
    MonotoneOn (phase c w) (Icc 0 c) :=
  monoOn_segment (dphase hw) (fun _ hz => div_nonneg hz.1
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- The Riccati equation bounds the log-density drop across a strip with reaction ≥ G. -/
theorem phase_strip {c G w l r : ℝ} (hc : 0 < c) (hw : 0 < w)
    (hw2 : w^2 = G-c^2/4) (hlr : l ≤ r) {n z g : ℝ → ℝ}
    (hn : ∀ y, 0 < n y) (dn : ∀ y, HasDerivAt n (-z y*n y) y)
    (dz : ∀ y, HasDerivAt z (z y ^ 2-c*z y+g y) y)
    (hz : ∀ y, z y ∈ Icc 0 c) (hg : ∀ y ∈ Icc l r, G ≤ g y) :
    log (n l) - log (n r) < c*π/(2*w) := by
  let f := fun y => phase c w (z y)+log (n y)
  have df y : HasDerivAt f ((z y / den c w (z y))*(g y-G)) y := by
    apply (((dphase hw (z y)).comp y (dz y)).add ((dn y).log (hn y).ne')).congr_deriv
    have hq : 0 < den c w (z y) := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hw)
    have hid : z y^2 - c*z y + g y = den c w (z y) + (g y-G) := by unfold den; nlinarith only [hw2]
    rw [hid]; field_simp [hq.ne', (hn y).ne'] ; ring
  have hinc := monoOn_segment df (fun y hy => mul_nonneg
    (div_nonneg (hz y).1 (add_nonneg (sq_nonneg _) (sq_nonneg _))) (sub_nonneg.mpr (hg y hy)))
  have increase := hinc (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr
  change phase c w (z l)+log (n l) ≤ phase c w (z r)+log (n r) at increase
  have lower := phase_monotone hw (left_mem_Icc.mpr hc.le) (hz l) (hz l).1
  have upper := phase_monotone hw (hz r) (right_mem_Icc.mpr hc.le) (hz r).2
  linarith only [increase,lower,upper,phase_range hc hw]

noncomputable def stripGrowth (κ d a b : ℝ) :=
  (1-b) / (1 + d/(1-d) * exp (-(κ*a/4)))

/-- On a true wave, the remaining matrix odds are exponentially small behind the front. -/
theorem matrix_bound {c κ d : ℝ} (hc : 0 < c) (hk : 0 < κ) (hd : d < 1)
    {n p m : ℝ → ℝ} (hn : ∀ y, 0 < n y ∧ n y < 1) (hm : ∀ y, 0 < m y ∧ m y < d)
    (dn : ∀ y, HasDerivAt n (p y) y)
    (dp : ∀ y, HasDerivAt p (-c*p y-(1-n y)*n y*(1-m y)) y)
    (dm : ∀ y, HasDerivAt m (κ/c*m y*(1-m y)*n y) y)
    (ne : Tendsto n atTop (𝓝 0)) (pe : Tendsto p atTop (𝓝 0))
    (me : Tendsto m atTop (𝓝 d)) :
    ∀ y, 0 ≤ p y+c*n y ∧ m y/(1-m y)*exp (κ/c^2*n y) ≤ d/(1-d) := by
  have dm1 y : 0 < 1-m y := sub_pos.mpr ((hm y).2.trans hd)
  have dJ y : HasDerivAt (fun t => p t+c*n t) (-((1-n y)*n y*(1-m y))) y := by
    apply ((dp y).add ((dn y).const_mul c)).congr_deriv; ring
  have jmono := (strictAnti_of_hasDerivAt_neg dJ (fun y => neg_lt_zero.mpr
    (mul_pos (mul_pos (sub_pos.mpr (hn y).2) (hn y).1) (dm1 y)))).antitone
  have je : Tendsto (fun t => p t+c*n t) atTop (𝓝 0) := by simpa using pe.add (ne.const_mul c)
  have dS y : HasDerivAt (fun t => m t/(1-m t)*exp (κ/c^2*n t))
      (m y/(1-m y)*exp (κ/c^2*n y)*(κ/c^2)*(p y+c*n y)) y := by
    apply (((dm y).div ((dm y).const_sub 1) (dm1 y).ne').mul (((dn y).const_mul (κ/c^2)).exp)).congr_deriv
    simp only [Pi.div_apply] 
    field_simp [hc.ne', (dm1 y).ne'] ; ring
  have smono := monotone_of_hasDerivAt_nonneg dS (fun y => mul_nonneg (mul_nonneg
    (mul_nonneg (div_nonneg (hm y).1.le (dm1 y).le) (exp_pos _).le)
    (div_nonneg hk.le (sq_nonneg c)))
    (jmono.le_of_tendsto je y))
  have se : Tendsto (fun t => m t/(1-m t)*exp (κ/c^2*n t)) atTop (𝓝 (d/(1-d))) := by
    simpa using (me.div (tendsto_const_nhds.sub me) (sub_pos.mpr hd).ne').mul (Real.continuous_exp.continuousAt.tendsto.comp (ne.const_mul (κ/c^2)))
  exact fun y => ⟨jmono.le_of_tendsto je y, smono.ge_of_tendsto se y⟩


private theorem strip_reaction {κ c a b d n m : ℝ} (hk : 0 < κ) (hc : 0 < c)
    (hc2 : c ≤ 2) (hd : 0 < d) (hd1 : d < 1) (ha : 0 < a)
    (hb : b < 1) (hn : n ∈ Icc a b) (hm : 0 < m ∧ m < d)
    (odds : m/(1-m)*exp (κ/c^2*n) ≤ d/(1-d)) :
    stripGrowth κ d a b ≤ (1-n)*(1-m) := by
  have hc4 : c^2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc2) (show 0 ≤ 2+c by linarith)]
  have hkn : κ*(a/4) ≤ κ*(n/c^2) := by
    apply mul_le_mul_of_nonneg_left _ hk.le
    apply (div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hc)).2
    nlinarith [mul_le_mul_of_nonneg_left hc4 ha.le,hn.1]
  have expbound : exp (κ*a/4) ≤ exp (κ/c^2*n) := exp_le_exp.mpr (by
    calc κ*a/4 = κ*(a/4) := by ring
         _ ≤ κ*(n/c^2) := hkn
         _ = κ/c^2*n := by ring)
  have h1 : 0 < 1-m := by linarith [hm.2]
  have h2 : m/(1-m)*exp (κ*a/4) ≤ d/(1-d) :=
    (mul_le_mul_of_nonneg_left expbound (div_nonneg hm.1.le h1.le)).trans odds
  let B := d/(1-d)*exp (-(κ*a/4))
  have B0 : 0 ≤ B := mul_nonneg (div_nonneg hd.le (sub_pos.mpr hd1).le) (exp_pos _).le
  have oddsB : m/(1-m) ≤ B := by
    simpa [B, exp_neg,div_eq_mul_inv] using (le_div_iff₀ (exp_pos (κ*a/4))).2 h2
  have Bbound := (div_le_iff₀ h1).1 oddsB
  have hm' : 1/(1+B) ≤ 1-m := (div_le_iff₀ (by linarith)).2 (by nlinarith only [Bbound])
  change (1-b)/(1+B) ≤ _
  rw [div_eq_mul_one_div]
  exact mul_le_mul (sub_le_sub_left hn.2 1) hm' (by positivity) (by linarith [hn.2])

private theorem levels {n : ℝ → ℝ} (hn : Continuous n) (back : Tendsto n atBot (𝓝 1))
    (front : Tendsto n atTop (𝓝 0)) {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    ∃ y, n y = v := by
  obtain ⟨l,hl⟩ := (front.eventually (eventually_lt_nhds hv)).exists
  obtain ⟨r,hr⟩ := (back.eventually (eventually_gt_nhds hv1)).exists
  exact mem_range_of_exists_le_of_exists_ge hn ⟨l,hl.le⟩ ⟨r,hr.le⟩

/-- Any travelling wave in the original registry obeys the finite-degradation bound. -/
theorem wave_bound {κ d c a b : ℝ} (hk : 0 < κ) (hd : 0 < d) (hd1 : d < 1)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (wave : c ∈ waveSpeeds κ d) :
    4*stripGrowth κ d a b*(log (b/a))^2 ≤ c^2*((log (b/a))^2+π^2) := by
  obtain ⟨hc,n,p,m,H,V,back,front⟩ := wave
  have hn y := (V y).1
  have hn1 y := (V y).2.1
  have hp y := (V y).2.2.1
  have hm y : 0 < m y ∧ m y < d := ((V y).2.2.2).resolve_left (fun h => hd.ne' h.1)
  have dn y := (H y).1
  have dp y := (H y).2.1
  have dm y := (H y).2.2
  let R := log (b/a)
  let G := stripGrowth κ d a b
  have Rpos : 0 < R := log_pos ((one_lt_div ha).2 hab)
  have bpos := ha.trans hab
  have Dpos : 0 < 1+d/(1-d)*exp (-(κ*a/4)) := by
    have := div_pos hd (sub_pos.mpr hd1); positivity
  have G1 : G ≤ 1 := by
    apply (div_le_iff₀ Dpos).2
    have hdexp := mul_pos (div_pos hd (sub_pos.mpr hd1)) (exp_pos (-(κ*a/4)))
    linarith
  change 4*G*R^2 ≤ c^2*(R^2+π^2)
  by_cases hG : 4*G ≤ c^2
  · nlinarith only [mul_le_mul_of_nonneg_right hG (sq_nonneg R),mul_nonneg (sq_nonneg c) (sq_nonneg π)]
  have c2 : c ≤ 2 := by nlinarith only [G1,lt_of_not_ge hG,sq_nonneg (c-2)]
  have bound := matrix_bound hc hk hd1 (fun y => ⟨hn y,hn1 y⟩) hm dn dp dm
    front.fst_nhds front.snd_nhds.fst_nhds front.snd_nhds.snd_nhds
  have ncont := continuous_iff_continuousAt.mpr (fun y => (dn y).continuousAt)
  have anti := strictAnti_of_hasDerivAt_neg dn hp
  obtain ⟨l,hl⟩ := levels ncont back.fst_nhds front.fst_nhds bpos hb
  obtain ⟨r,hr⟩ := levels ncont back.fst_nhds front.fst_nhds ha (hab.trans hb)
  have lr : l ≤ r := by by_contra! h; have := anti h; linarith only [this,hr,hl,hab]
  let z := fun y => -(p y)/n y
  let g := fun y => (1-n y)*(1-m y)
  have zrange y : z y ∈ Icc 0 c := ⟨div_nonneg (by linarith [hp y]) (hn y).le,
    (div_le_iff₀ (hn y)).2 (by linarith [(bound y).1])⟩
  have dz y : HasDerivAt z (z y^2-c*z y+g y) y := by
    apply ((dp y).neg.div (dn y) (hn y).ne').congr_deriv
    dsimp [z,g]; field_simp [(hn y).ne'] ; ring
  have dn' y : HasDerivAt n (-z y*n y) y := by
    apply (dn y).congr_deriv; dsimp [z]; field_simp [(hn y).ne']
  have gbound y (hy : y ∈ Icc l r) : G ≤ g y := by
    apply strip_reaction hk hc c2 hd hd1 ha hb _ (hm y) (bound y).2
    have h₁ := anti.antitone hy.2
    have h₂ := anti.antitone hy.1
    exact ⟨hr ▸ h₁,hl ▸ h₂⟩
  let w := sqrt (G-c^2/4)
  have gap : 0 < G-c^2/4 := by linarith only [lt_of_not_ge hG]
  have wpos : 0 < w := sqrt_pos.2 gap
  have ww : w^2 = G-c^2/4 := sq_sqrt gap.le
  have strip := phase_strip hc wpos ww lr hn dn' dz zrange gbound
  rw [hl,hr,← log_div bpos.ne' ha.ne'] at strip
  have narrow : R*(2*w) < c*π := (lt_div_iff₀ (by positivity)).1 strip
  have squared := mul_self_lt_mul_self (show 0 ≤ R*(2*w) by positivity) narrow
  nlinarith only [squared,show R^2*w^2=R^2*(G-c^2/4) from congrArg (fun x => R^2*x) ww]

noncomputable def lowerSpeed (κ d a b : ℝ) :=
  2 * sqrt (stripGrowth κ d a b * (log (b/a))^2 / ((log (b/a))^2 + π^2))

theorem minimal_bound {κ d a b : ℝ} (hk : 0 < κ) (hd : 0 < d) (hd1 : d < 1)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (existsWave : (waveSpeeds κ d).Nonempty) :
    lowerSpeed κ d a b ≤ minimalSpeed κ d := by
  apply le_csInf existsWave
  intro c w
  have E := wave_bound hk hd hd1 ha hab hb w
  have hden : 0 < (log (b/a))^2 + π^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos pi_pos)
  have h := (div_le_iff₀ hden).2 (show stripGrowth κ d a b*(log (b/a))^2 ≤
    (c/2)^2*((log (b/a))^2+π^2) by linarith only [E])
  have := sqrt_le_iff.mpr ⟨show 0 ≤ c/2 by linarith [w.1],h⟩
  unfold lowerSpeed; linarith only [this]

end TumourInvasion
